import PubLean04Normalize
import PubLean04Classifier

namespace PubLean02
open Finset
lemma relabel_kernel_zero (p : Equiv.Perm V) (B R : Graph)
    (rank : PubLean03.BalancedKernelZero B R) :
    PubLean03.BalancedKernelZero (relabel p B) (relabel p R) := by
  intro z hz hker
  let w : V → ℚ := fun i => z (p i)
  have hw : PubLean03.mass w univ = 0 := by
    unfold PubLean03.mass at hz ⊢
    rw [←hz]
    exact Equiv.sum_comp p z
  have hwk : PubLean03.PairKernel B R w := by
    intro e he
    have hm : e.map p.toEmbedding ∈ relabel p B ∪ relabel p R := by
      rcases Finset.mem_union.mp he with hb|hr
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)
    have hh := hker _ hm
    unfold PubLean03.mass at hh ⊢
    rw [Finset.sum_map] at hh
    exact hh
  have heq := rank w hw hwk
  funext j
  have hh := congrFun heq (p.symm j)
  simpa [w] using hh

lemma relabel_colored (p : Equiv.Perm V) (B R : Graph) :
    colored (relabel p B) (relabel p R) =
      (colored B R).image (fun a => (a.1,a.2.map p.toEmbedding)) := by
  unfold colored relabel
  rw [Finset.image_union]
  simp only [Finset.image_image,Function.comp_def]

theorem central_colored_classification (B R : Graph)
    (hcB : ∀ e∈B,e.card=2) (hcR : ∀ e∈R,e.card=2)
    (count : B.card+R.card=6)
    (bad : ¬∃ T : E, T.card=3 ∧ Good B R T)
    (rank : PubLean03.BalancedKernelZero B R) :
    ∃ p : Equiv.Perm V, ∃ k : Fin 5,
      (colored B R).image (fun a => (a.1,a.2.map p.toEmbedding)) = graphRep k := by
  obtain ⟨e,he,f,hf,hd⟩ := two_disjoint_edges B R count hcB hcR bad rank
  have he2 : e.card=2 := (Finset.mem_union.mp he).elim (hcB e) (hcR e)
  have hf2 : f.card=2 := (Finset.mem_union.mp hf).elim (hcB f) (hcR f)
  obtain ⟨p,hpe,hpf⟩ := normalize_two_edges e f he2 hf2 hd
  have cap : ∀ a ∈ relabel p B, a.card=2 := by
    intro a ha
    unfold relabel at ha
    obtain ⟨f,hf,heq⟩ := Finset.mem_image.mp ha
    rw [←heq,Finset.card_map]
    exact hcB f hf
  have car : ∀ a ∈ relabel p R, a.card=2 := by
    intro a ha
    unfold relabel at ha
    obtain ⟨f,hf,heq⟩ := Finset.mem_image.mp ha
    rw [←heq,Finset.card_map]
    exact hcR f hf
  have hcount : (relabel p B).card + (relabel p R).card ≤ 6 := by
    have := relabel_size p B
    have := relabel_size p R
    omega
  have pm : selectedTwo ⊆ relabel p B ∪ relabel p R := by
    have lift_mem (a : E) (ha : a ∈ B∪R) :
        a.map p.toEmbedding ∈ relabel p B ∪ relabel p R := by
      rcases Finset.mem_union.mp ha with h|h
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    intro a ha
    simp [selectedTwo] at ha
    rcases ha with rfl|rfl
    · simpa [hpe] using lift_mem e he
    · simpa [hpf] using lift_mem f hf
  have bad' : ¬∃ T : E,T.card=3 ∧ Good (relabel p B) (relabel p R) T := by
    rintro ⟨T,ht,hg⟩
    exact bad ⟨T.map p.symm.toEmbedding,by simpa using ht,relabel_good_back p B R T hg⟩
  obtain ⟨q,k,hq⟩ := normalized_colored_classification _ _ cap car hcount pm bad' (relabel_kernel_zero p B R rank)
  refine ⟨p.trans q,k,?_⟩
  rw [relabel_colored,Finset.image_image] at hq
  simpa [Function.comp_def,Finset.map_map] using hq
end PubLean02

namespace PubLean03
open Finset
theorem central_obstruction_classification (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (A : System) (acard : A.card = 6) (tight : Tight x A)
    (eachRejects : ∀ r ∈ A, ∃ T : E, T.card = 3 ∧ ¬ RowGood T r)
    (rank : FullRowRank A) (bad : NoTriplet A) :
    x = (fun _ => (1/2 : ℚ)) ∧ ∃ p : Equiv.Perm V, ∃ k : Fin 5,
      (PubLean02.colored (blueEdges A) (redEdges A)).image
        (fun a => (a.1,a.2.map p.toEmbedding)) = PubLean02.graphRep k := by
  obtain ⟨hu,hcount,hB,hR,hbad⟩ := central_graph_reduction x hx total A acard tight eachRejects rank bad
  exact ⟨hu,PubLean02.central_colored_classification _ _ hB hR hcount hbad
    (central_graph_balanced_kernel x hx total A acard tight eachRejects rank bad)⟩
end PubLean03

#print axioms PubLean02.central_colored_classification
#print axioms PubLean03.central_obstruction_classification
#check PubLean03.central_obstruction_classification
