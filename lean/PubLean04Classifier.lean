import PubLean04CertTile0
import PubLean04CertTile1
import PubLean04CertTile2
import PubLean04CertTile3
import PubLean04CertTile4
import PubLean04CertTile5
import PubLean04CertTile6
import PubLean04CertTile7
import PubLean04CertTile8

namespace PubLean02
open Finset
lemma group_exists (b : Fin 4) (t : Fin 9) (G : Finset Colored)
    (hG : G ∈ (colorSets (tileVec t)).image (fun rest => baseVec b ∪ rest)) :
    ∃ w, Valid G w := by
  fin_cases b <;> fin_cases t
  · exact cert0_exists G hG
  · exact cert1_exists G hG
  · exact cert2_exists G hG
  · exact cert3_exists G hG
  · exact cert4_exists G hG
  · exact cert5_exists G hG
  · exact cert6_exists G hG
  · exact cert7_exists G hG
  · exact cert8_exists G hG
  · exact cert9_exists G hG
  · exact cert10_exists G hG
  · exact cert11_exists G hG
  · exact cert12_exists G hG
  · exact cert13_exists G hG
  · exact cert14_exists G hG
  · exact cert15_exists G hG
  · exact cert16_exists G hG
  · exact cert17_exists G hG
  · exact cert18_exists G hG
  · exact cert19_exists G hG
  · exact cert20_exists G hG
  · exact cert21_exists G hG
  · exact cert22_exists G hG
  · exact cert23_exists G hG
  · exact cert24_exists G hG
  · exact cert25_exists G hG
  · exact cert26_exists G hG
  · exact cert27_exists G hG
  · exact cert28_exists G hG
  · exact cert29_exists G hG
  · exact cert30_exists G hG
  · exact cert31_exists G hG
  · exact cert32_exists G hG
  · exact cert33_exists G hG
  · exact cert34_exists G hG
  · exact cert35_exists G hG
lemma graph_pool_has_certificate (G : Finset Colored) (hG : G ∈ localGraphPool) : ∃ w, Valid G w := by
  obtain ⟨base,hbase,hG⟩ := Finset.mem_biUnion.mp hG
  obtain ⟨rest,hrest,rfl⟩ := Finset.mem_image.mp hG
  obtain ⟨D,hD,hrest⟩ := Finset.mem_biUnion.mp hrest
  rw [←base_vec_exact] at hbase
  rw [←tile_vec_exact] at hD
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hbase
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hD
  exact group_exists b t _ (Finset.mem_image.mpr ⟨rest,hrest,rfl⟩)
/-- The witness theorem excludes the first two certificate forms by the
    hypotheses, and returns a genuine colored isomorphism in the third. -/
theorem normalized_colored_classification (B R : Graph)
    (hcB : ∀ e∈B, e.card=2) (hcR : ∀ e∈R, e.card=2)
    (count : B.card+R.card≤6) (pm : selectedTwo ⊆ B∪R)
    (bad : ¬∃ T : E, T.card=3 ∧ Good B R T)
    (rank : PubLean03.BalancedKernelZero B R) :
    ∃ p : Equiv.Perm V, ∃ k : Fin 5,
      (colored B R).image (fun a => (a.1,a.2.map p.toEmbedding)) = graphRep k := by
  obtain ⟨w,hw⟩ := graph_pool_has_certificate _ (normalized_in_local_graph_pool B R hcB hcR count pm bad)
  cases w with
  | triplet T =>
    change T.card = 3 ∧ ∀ a ∈ colored B R, (if a.1 then ¬a.2 ⊆ Tᶜ else ¬a.2 ⊆ T) at hw
    exfalso
    apply bad
    refine ⟨T,hw.1,?_,?_⟩
    · intro e he
      have hh := hw.2 (true,e) ((colored_mem _ _ _).mpr (Or.inl ⟨rfl,he⟩))
      simpa using hh
    · intro e he
      have hh := hw.2 (false,e) ((colored_mem _ _ _).mpr (Or.inr ⟨rfl,he⟩))
      simpa using hh
  | kernel z i =>
    change (∑ j, z j) = 0 ∧ z i ≠ 0 ∧ ∀ a∈colored B R, (∑ j∈a.2,z j)=0 at hw
    let zQ : V → ℚ := fun j => z j
    have hz : PubLean03.mass zQ univ = 0 := by
      unfold PubLean03.mass
      dsimp [zQ]
      exact_mod_cast hw.1
    have hker : PubLean03.PairKernel B R zQ := by
      intro e he
      unfold PubLean03.mass
      dsimp [zQ]
      rcases Finset.mem_union.mp he with hb|hr
      · have hh := hw.2.2 (true,e) ((colored_mem _ _ _).mpr (Or.inl ⟨rfl,hb⟩))
        exact_mod_cast hh
      · have hh := hw.2.2 (false,e) ((colored_mem _ _ _).mpr (Or.inr ⟨rfl,hr⟩))
        exact_mod_cast hh
    have eq := rank zQ hz hker
    have eqi := congrFun eq i
    change (z i : ℚ) = 0 at eqi
    exact False.elim (hw.2.1 (by exact_mod_cast eqi))
  | iso p q k =>
    change (∀ i, q (p i) = i ∧ p (q i) = i) ∧ (colored B R).image (fun a => (a.1,a.2.image p)) = graphRep k at hw
    let perm : Equiv.Perm V := ⟨p,q,(fun i => (hw.1 i).1),(fun i => (hw.1 i).2)⟩
    exact ⟨perm,k,by simpa [perm,Finset.map_eq_image] using hw.2⟩

end PubLean02
