import PubLean04BNormalize

namespace PubLean04B
open Finset
open scoped BigOperators

def pair0 : E := {0,1}
def pair1 : E := {2,3}
def pair2 : E := {4,5}
def pairs : Finset E := {pair0,pair1,pair2}
def choices (P : E) : Finset E := ((univ:E) \ P).image (fun i=>insert i P)
def pairedRows : Finset E := pairs.biUnion choices
def forwardRows : Finset E := {{0,1,2},{0,1,3},{2,3,4},{2,3,5},{4,5,0},{4,5,1}}
def backwardRows : Finset E := {{0,1,4},{0,1,5},{4,5,2},{4,5,3},{2,3,0},{2,3,1}}
def countPair (S : Finset E) (P : E) : ℕ := (S.filter (fun T => P⊆T)).card
def crosses (S : Finset E) : Prop :=
  ∀ i j:V, i≠j → countPair S {i,j} = if j=standardPartner i then 2 else 1

instance (S:Finset E) : Decidable (crosses S) := by unfold crosses; infer_instance

lemma one_pair_check : ∀ T:E, T.card=3 →
    (if pair0⊆T then 1 else 0)+(if pair1⊆T then 1 else 0)+(if pair2⊆T then 1 else 0) ≤ (1:ℕ) := by decide
lemma paired_row_check : ∀ T:E, T.card=3 →
    (pair0⊆T ∨ pair1⊆T ∨ pair2⊆T) → T∈pairedRows := by decide
lemma choices_filter_check : ∀ T∈pairedRows, ∀ P∈pairs, P⊆T ↔ T∈choices P := by
  intro T hT P hP
  have hp (Q:E) (hq:Q∈pairs) : Q.card=2 := by
    simp [pairs] at hq
    rcases hq with rfl|rfl|rfl <;> decide
  obtain ⟨Q,hQ,hqt⟩ := Finset.mem_biUnion.mp hT
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hqt
  have hqnot := (Finset.mem_sdiff.mp hq).2
  have htcard : (insert q Q).card=3 := by rw [Finset.card_insert_of_not_mem hqnot,hp Q hQ]
  constructor
  · intro hs
    have hc : ((insert q Q) \ P).card=1 := by rw [Finset.card_sdiff hs,htcard,hp P hP]
    obtain ⟨r,hr⟩ := card_eq_one.mp hc
    have hm : r∈(insert q Q)\P := by rw [hr]; simp
    have hnot := (mem_sdiff.mp hm).2
    have he : insert r P = insert q Q := by
      apply eq_of_subset_of_card_le
      · exact insert_subset_iff.mpr ⟨(mem_sdiff.mp hm).1,hs⟩
      · rw [card_insert_of_not_mem hnot,hp P hP,htcard]
    exact Finset.mem_image.mpr ⟨r,mem_sdiff.mpr ⟨mem_univ _,hnot⟩,he⟩
  · intro h
    obtain ⟨r,_,he⟩ := Finset.mem_image.mp h
    rw [←he]
    exact subset_insert _ _

def choose0 : Fin 6 → Finset E := ![{{0,1,2},{0,1,3}},{{0,1,2},{0,1,4}},{{0,1,2},{0,1,5}},{{0,1,3},{0,1,4}},{{0,1,3},{0,1,5}},{{0,1,4},{0,1,5}}]
lemma choose0_exact : univ.image choose0 = (choices pair0).powersetCard 2 := by decide
def choose1 : Fin 6 → Finset E := ![{{0,2,3},{1,2,3}},{{0,2,3},{2,3,4}},{{0,2,3},{2,3,5}},{{1,2,3},{2,3,4}},{{1,2,3},{2,3,5}},{{2,3,4},{2,3,5}}]
lemma choose1_exact : univ.image choose1 = (choices pair1).powersetCard 2 := by decide
def choose2 : Fin 6 → Finset E := ![{{0,4,5},{1,4,5}},{{0,4,5},{2,4,5}},{{0,4,5},{3,4,5}},{{1,4,5},{2,4,5}},{{1,4,5},{3,4,5}},{{2,4,5},{3,4,5}}]
lemma choose2_exact : univ.image choose2 = (choices pair2).powersetCard 2 := by decide


set_option maxHeartbeats 0 in
set_option maxRecDepth 2000 in
lemma cycle_group0 (b c : Fin 6)
    (h : crosses (choose0 0∪choose1 b∪choose2 c)) :
    choose0 0∪choose1 b∪choose2 c=forwardRows ∨ choose0 0∪choose1 b∪choose2 c=backwardRows := by
  fin_cases b <;> fin_cases c
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 0∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 0∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 0∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 0∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 0∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 0∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 1∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 1∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 1∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 1∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 1∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 1∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 2∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 2∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 2∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 2∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 2∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 2∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 3∪choose2 0) {1,2} ≠ 1) (h 1 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 3∪choose2 1) {1,2} ≠ 1) (h 1 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 3∪choose2 2) {1,2} ≠ 1) (h 1 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 3∪choose2 3) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 3∪choose2 4) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 3∪choose2 5) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 4∪choose2 0) {1,2} ≠ 1) (h 1 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 4∪choose2 1) {1,2} ≠ 1) (h 1 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 4∪choose2 2) {1,2} ≠ 1) (h 1 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 4∪choose2 3) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 4∪choose2 4) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 4∪choose2 5) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact Or.inl (by decide)
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 5∪choose2 1) {1,4} ≠ 1) (h 1 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 5∪choose2 2) {1,4} ≠ 1) (h 1 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 5∪choose2 3) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 5∪choose2 4) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 0∪choose1 5∪choose2 5) {0,4} ≠ 1) (h 0 4 (by decide)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000 in
lemma cycle_group1 (b c : Fin 6)
    (h : crosses (choose0 1∪choose1 b∪choose2 c)) :
    choose0 1∪choose1 b∪choose2 c=forwardRows ∨ choose0 1∪choose1 b∪choose2 c=backwardRows := by
  fin_cases b <;> fin_cases c
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 0∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 0∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 0∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 0∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 0∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 0∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 1∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 1∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 1∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 1∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 1∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 1∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 2∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 2∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 2∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 2∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 2∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 2∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 3∪choose2 0) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 3∪choose2 1) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 3∪choose2 2) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 3∪choose2 3) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 3∪choose2 4) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 3∪choose2 5) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 4∪choose2 0) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 4∪choose2 1) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 4∪choose2 2) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 4∪choose2 3) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 4∪choose2 4) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 4∪choose2 5) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 5∪choose2 0) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 5∪choose2 1) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 5∪choose2 2) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 5∪choose2 3) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 5∪choose2 4) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 1∪choose1 5∪choose2 5) {0,3} ≠ 1) (h 0 3 (by decide)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000 in
lemma cycle_group2 (b c : Fin 6)
    (h : crosses (choose0 2∪choose1 b∪choose2 c)) :
    choose0 2∪choose1 b∪choose2 c=forwardRows ∨ choose0 2∪choose1 b∪choose2 c=backwardRows := by
  fin_cases b <;> fin_cases c
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 0∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 0∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 0∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 0∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 0∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 0∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 1∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 1∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 1∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 1∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 1∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 1∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 2∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 2∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 2∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 2∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 2∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 2∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 3∪choose2 0) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 3∪choose2 1) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 3∪choose2 2) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 3∪choose2 3) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 3∪choose2 4) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 3∪choose2 5) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 4∪choose2 0) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 4∪choose2 1) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 4∪choose2 2) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 4∪choose2 3) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 4∪choose2 4) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 4∪choose2 5) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 5∪choose2 0) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 5∪choose2 1) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 5∪choose2 2) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 5∪choose2 3) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 5∪choose2 4) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 2∪choose1 5∪choose2 5) {0,3} ≠ 1) (h 0 3 (by decide)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000 in
lemma cycle_group3 (b c : Fin 6)
    (h : crosses (choose0 3∪choose1 b∪choose2 c)) :
    choose0 3∪choose1 b∪choose2 c=forwardRows ∨ choose0 3∪choose1 b∪choose2 c=backwardRows := by
  fin_cases b <;> fin_cases c
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 0∪choose2 0) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 0∪choose2 1) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 0∪choose2 2) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 0∪choose2 3) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 0∪choose2 4) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 0∪choose2 5) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 1∪choose2 0) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 1∪choose2 1) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 1∪choose2 2) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 1∪choose2 3) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 1∪choose2 4) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 1∪choose2 5) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 2∪choose2 0) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 2∪choose2 1) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 2∪choose2 2) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 2∪choose2 3) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 2∪choose2 4) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 2∪choose2 5) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 3∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 3∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 3∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 3∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 3∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 3∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 4∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 4∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 4∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 4∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 4∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 4∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 5∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 5∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 5∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 5∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 5∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 3∪choose1 5∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000 in
lemma cycle_group4 (b c : Fin 6)
    (h : crosses (choose0 4∪choose1 b∪choose2 c)) :
    choose0 4∪choose1 b∪choose2 c=forwardRows ∨ choose0 4∪choose1 b∪choose2 c=backwardRows := by
  fin_cases b <;> fin_cases c
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 0∪choose2 0) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 0∪choose2 1) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 0∪choose2 2) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 0∪choose2 3) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 0∪choose2 4) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 0∪choose2 5) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 1∪choose2 0) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 1∪choose2 1) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 1∪choose2 2) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 1∪choose2 3) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 1∪choose2 4) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 1∪choose2 5) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 2∪choose2 0) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 2∪choose2 1) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 2∪choose2 2) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 2∪choose2 3) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 2∪choose2 4) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 2∪choose2 5) {0,3} ≠ 1) (h 0 3 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 3∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 3∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 3∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 3∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 3∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 3∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 4∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 4∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 4∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 4∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 4∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 4∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 5∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 5∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 5∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 5∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 5∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 4∪choose1 5∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000 in
lemma cycle_group5 (b c : Fin 6)
    (h : crosses (choose0 5∪choose1 b∪choose2 c)) :
    choose0 5∪choose1 b∪choose2 c=forwardRows ∨ choose0 5∪choose1 b∪choose2 c=backwardRows := by
  fin_cases b <;> fin_cases c
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 0∪choose2 0) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 0∪choose2 1) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 0∪choose2 2) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 0∪choose2 3) {1,4} ≠ 1) (h 1 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 0∪choose2 4) {1,4} ≠ 1) (h 1 4 (by decide)))
  · exact Or.inr (by decide)
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 1∪choose2 0) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 1∪choose2 1) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 1∪choose2 2) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 1∪choose2 3) {1,2} ≠ 1) (h 1 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 1∪choose2 4) {1,2} ≠ 1) (h 1 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 1∪choose2 5) {1,2} ≠ 1) (h 1 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 2∪choose2 0) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 2∪choose2 1) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 2∪choose2 2) {0,4} ≠ 1) (h 0 4 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 2∪choose2 3) {1,2} ≠ 1) (h 1 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 2∪choose2 4) {1,2} ≠ 1) (h 1 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 2∪choose2 5) {1,2} ≠ 1) (h 1 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 3∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 3∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 3∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 3∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 3∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 3∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 4∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 4∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 4∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 4∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 4∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 4∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 5∪choose2 0) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 5∪choose2 1) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 5∪choose2 2) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 5∪choose2 3) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 5∪choose2 4) {0,2} ≠ 1) (h 0 2 (by decide)))
  · exact False.elim ((by decide : countPair (choose0 5∪choose1 5∪choose2 5) {0,2} ≠ 1) (h 0 2 (by decide)))

lemma cycle_certificate :
    ∀ A∈(choices pair0).powersetCard 2, ∀ B∈(choices pair1).powersetCard 2,
    ∀ C∈(choices pair2).powersetCard 2,
      crosses (A∪B∪C) → A∪B∪C=forwardRows ∨ A∪B∪C=backwardRows := by
  intro A hA B hB C hC h
  rw [←choose0_exact] at hA
  rw [←choose1_exact] at hB
  rw [←choose2_exact] at hC
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hC
  fin_cases a
  · exact cycle_group0 b c h
  · exact cycle_group1 b c h
  · exact cycle_group2 b c h
  · exact cycle_group3 b c h
  · exact cycle_group4 b c h
  · exact cycle_group5 b c h

lemma pair_occurrence_count (U : V→Finset R) (i j:V) :
    (univ.filter (fun r:R => ({i,j}:E)⊆row U r)).card = (U i∩U j).card := by
  congr 1
  ext r
  simp [row,Finset.insert_subset_iff,Finset.singleton_subset_iff]

lemma paired_row_occurs (U : V→Finset R) (hcard : ∀ r,(row U r).card=3)
    (hmatch : ∀ i, neigh U i={standardPartner i}) (r:R) :
    row U r∈pairedRows := by
  have hc0 : (U 0∩U 1).card=2 := by
    have h : (1:V)∈neigh U 0 := by rw [hmatch]; decide
    exact (Finset.mem_filter.mp h).2.2
  have hc1 : (U 2∩U 3).card=2 := by
    have h : (3:V)∈neigh U 2 := by rw [hmatch]; decide
    exact (Finset.mem_filter.mp h).2.2
  have hc2 : (U 4∩U 5).card=2 := by
    have h : (5:V)∈neigh U 4 := by rw [hmatch]; decide
    exact (Finset.mem_filter.mp h).2.2
  let c : R→ℕ := fun r => (if pair0⊆row U r then 1 else 0)+(if pair1⊆row U r then 1 else 0)+(if pair2⊆row U r then 1 else 0)
  have hc : ∀ r,c r≤1 := fun r=>one_pair_check _ (hcard r)
  have htotal : (∑ r,c r)=6 := by
    unfold c
    simp_rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const_nat]
    simp only [Nat.mul_one]
    change (univ.filter (fun r:R=>({0,1}:E)⊆row U r)).card+
      (univ.filter (fun r:R=>({2,3}:E)⊆row U r)).card+
      (univ.filter (fun r:R=>({4,5}:E)⊆row U r)).card=6
    rw [pair_occurrence_count,pair_occurrence_count,pair_occurrence_count,hc0,hc1,hc2]
  have hr : c r=1 := by
    have hzero : (∑ s:R, (1-c s))=0 := by
      rw [Finset.sum_tsub_distrib univ (fun s _ => hc s),htotal]
      decide
    have hle : 1-c r ≤ ∑ s:R, (1-c s) := single_le_sum (f:=fun s:R=>1-c s) (fun s _ => Nat.zero_le _) (mem_univ r)
    have hcr := hc r
    omega
  apply paired_row_check _ (hcard r)
  by_cases h0:pair0⊆row U r
  · exact Or.inl h0
  · by_cases h1:pair1⊆row U r
    · exact Or.inr (Or.inl h1)
    · by_cases h2:pair2⊆row U r
      · exact Or.inr (Or.inr h2)
      · simp [c,h0,h1,h2] at hr


lemma row_inj_of_rank (U : V→Finset R) (rank : RowKernelZero U) :
    Function.Injective (row U) := by
  intro r s he
  by_contra hne
  let y : R→ℚ := fun t=> (if t=r then 1 else 0)-(if t=s then 1 else 0)
  have hker (i:V) : ∑ t∈U i,y t=0 := by
    have hmem : r∈U i ↔ s∈U i := by
      have hh : i∈row U r ↔ i∈row U s := by rw [he]
      simpa [row] using hh
    unfold y
    rw [Finset.sum_sub_distrib]
    by_cases hr:r∈U i
    · have hs := hmem.mp hr
      simp [hr,hs]
    · have hs : s∉U i := fun hs=>hr (hmem.mpr hs)
      simp [hr,hs]
  have hz := congrFun (rank y hker) r
  simp [y,hne] at hz

lemma count_pair_image (U : V→Finset R) (hinj : Function.Injective (row U)) (i j:V) :
    countPair (univ.image (row U)) {i,j} = (U i∩U j).card := by
  unfold countPair
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injective _ hinj,pair_occurrence_count]

theorem normalized_cycle (U : V→Finset R) (hcard : ∀ i,(U i).card=3)
    (hinj : Function.Injective U)
    (meet : ∀ i j,i≠j → (U i∩U j).Nonempty)
    (hrcard : ∀ r,(row U r).card=3) (hrinj : Function.Injective (row U))
    (hmatch : ∀ i,neigh U i={standardPartner i}) :
    (univ.image (row U))=forwardRows ∨ (univ.image (row U))=backwardRows := by
  let S : Finset E := univ.image (row U)
  have hsub : S⊆pairedRows := by
    intro T hT
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hT
    exact paired_row_occurs U hrcard hmatch r
  have hcross : crosses S := by
    intro i j hne
    rw [count_pair_image U hrinj]
    by_cases he:j=standardPartner i
    · have hm : j∈neigh U i := by rw [hmatch,he]; simp
      have hh := (Finset.mem_filter.mp hm).2.2
      rw [if_pos he]
      exact hh
    · have hnot2 : (U i∩U j).card≠2 := by
        intro h2
        have hm : j∈neigh U i := by simp [neigh,Ne.symm hne,h2]
        rw [hmatch] at hm
        exact he (mem_singleton.mp hm)
      have hpos : 1≤(U i∩U j).card := card_pos.mpr (meet i j hne)
      have hle : (U i∩U j).card≤3 := (card_le_card inter_subset_left).trans (hcard i).le
      have hnot3 : (U i∩U j).card≠3 := by
        intro h3
        have heq : U i∩U j=U i := eq_of_subset_of_card_le inter_subset_left (by rw [h3,hcard])
        have hs : U i⊆U j := by rw [←heq]; exact inter_subset_right
        exact hne (hinj (eq_of_subset_of_card_le hs (by rw [hcard,hcard])))
      simp [he]
      omega
  let A := S.filter (fun T=>pair0⊆T)
  let B := S.filter (fun T=>pair1⊆T)
  let C := S.filter (fun T=>pair2⊆T)
  have ha : A∈(choices pair0).powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro T hT
      exact (choices_filter_check T (hsub (Finset.mem_filter.mp hT).1) pair0 (by decide)).mp (Finset.mem_filter.mp hT).2
    · exact hcross 0 1 (by decide)
  have hb : B∈(choices pair1).powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro T hT
      exact (choices_filter_check T (hsub (Finset.mem_filter.mp hT).1) pair1 (by decide)).mp (Finset.mem_filter.mp hT).2
    · exact hcross 2 3 (by decide)
  have hc : C∈(choices pair2).powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro T hT
      exact (choices_filter_check T (hsub (Finset.mem_filter.mp hT).1) pair2 (by decide)).mp (Finset.mem_filter.mp hT).2
    · exact hcross 4 5 (by decide)
  have heq : A∪B∪C=S := by
    ext T
    constructor
    · intro hT
      rcases Finset.mem_union.mp hT with h|h
      · rcases Finset.mem_union.mp h with h|h
        · exact (mem_filter.mp h).1
        · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    · intro hT
      obtain ⟨P,hP,hC⟩ := Finset.mem_biUnion.mp (hsub hT)
      have hp := (choices_filter_check T (hsub hT) P hP).mpr hC
      simp [pairs] at hP
      rcases hP with rfl|rfl|rfl
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hT,hp⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hT,hp⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hT,hp⟩)
  have hh := cycle_certificate A ha B hb C hc (by rw [heq]; exact hcross)
  rw [heq] at hh
  exact hh

end PubLean04B
