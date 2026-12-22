import PubLean04Local
import PubLean04Rank

namespace PubLean02
open Finset

lemma other_of_card_two (e : E) (hc : e.card=2) (i : V) (hi : i ∈ e) : ∃ j, j ≠ i ∧ e={i,j} := by
  obtain ⟨a,b,hn,rfl⟩ := Finset.card_eq_two.mp hc
  simp at hi
  rcases hi with rfl|rfl
  · exact ⟨b,Ne.symm hn,rfl⟩
  · exact ⟨a,hn,by ext x; simp [or_comm]⟩

-- A local set-theoretic fact about three triangle edges.
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma triangle_intersections : ∀ a b c : V, a≠b → a≠c → b≠c → ∀ e : E, e.card=2 →
    ¬Disjoint e ({a,b}:E) → ¬Disjoint e ({a,c}:E) → ¬Disjoint e ({b,c}:E) → e ⊆ {a,b,c} := by decide

lemma intersecting_family (G : Graph) (hne : G.Nonempty) (two : ∀ e∈G, e.card=2)
    (inter : ∀ e∈G, ∀ f∈G, ¬Disjoint e f) :
    (∃ i : V, ∀ e∈G, i∈e) ∨ ∃ L : E, L.card=3 ∧ ∀ e∈G,e⊆L := by
  by_cases star : ∃ i : V, ∀ e∈G, i∈e
  · exact Or.inl star
  · push_neg at star
    obtain ⟨e,he⟩ := hne
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (two e he)
    obtain ⟨f,hf,hfa⟩ := star a
    obtain ⟨g,hg,hgb⟩ := star b
    obtain ⟨v,hv,hvf⟩ := Finset.not_disjoint_iff.mp (inter {a,b} he f hf)
    simp at hv
    have hb : b ∈ f := by rcases hv with rfl|rfl; exact False.elim (hfa hvf); exact hvf
    obtain ⟨c,hcb,hfeq⟩ := other_of_card_two f (two f hf) b hb
    subst f
    have hac : a≠c := by intro eq; apply hfa; simp [eq]
    obtain ⟨v',hvg,hv'⟩ := Finset.not_disjoint_iff.mp (inter {a,b} he g hg)
    simp at hvg
    have ha : a ∈ g := by rcases hvg with rfl|rfl; exact hv'; exact False.elim (hgb hv')
    obtain ⟨w,hw,hwg⟩ := Finset.not_disjoint_iff.mp (inter {b,c} hf g hg)
    simp at hw
    have hcg : c ∈ g := by rcases hw with rfl|rfl; exact False.elim (hgb hwg); exact hwg
    have g_eq : g={a,c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hcg⟩
      · rw [two g hg,Finset.card_pair hac]
    refine Or.inr ⟨{a,b,c},by simp [hab,hac,Ne.symm hcb],?_⟩
    intro k hk
    exact triangle_intersections a b c hab hac (Ne.symm hcb) k (two k hk)
      (inter k hk {a,b} he) (by rw [←g_eq]; exact inter k hk g hg) (inter k hk {b,c} hf)

def neighbors (G : Graph) (c : V) : E := G.biUnion (fun e=>e.erase c)

lemma neighbors_card (G : Graph) (c : V) (two : ∀ e∈G, e.card=2) (star : ∀ e∈G,c∈e) :
    (neighbors G c).card ≤ G.card := by
  unfold neighbors
  simpa using Finset.card_biUnion_le_card_mul G (fun e=>e.erase c) 1 (fun e he=>by rw [Finset.card_erase_of_mem (star e he),two e he])

lemma center_not_neighbor (G : Graph) (c : V) : c ∉ neighbors G c := by
  intro h
  obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp h
  exact (Finset.mem_erase.mp he).1 rfl

lemma star_red_rounding (B R : Graph) (c : V) (rCard : R.card ≤ 3)
    (twoR : ∀ e∈R,e.card=2) (starB : ∀ e∈B,c∈e) (starR : ∀ e∈R,c∈e) :
    ∃ T:E, T.card=3 ∧ Good B R T := by
  let N := neighbors R c
  have hn := neighbors_card R c twoR starR
  have hnot := center_not_neighbor R c
  let free : E := univ \ insert c N
  have hfree : 2 ≤ free.card := by
    dsimp [free]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_insert_of_not_mem hnot]
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨U,hU,hUc⟩ := Finset.exists_subset_card_eq hfree
  have hcU : c ∉ U := by intro h; exact (Finset.mem_sdiff.mp (hU h)).2 (Finset.mem_insert_self _ _)
  refine ⟨insert c U,by rw [Finset.card_insert_of_not_mem hcU,hUc],?_,?_⟩
  · intro e he hbad
    exact (Finset.mem_compl.mp (hbad (starB e he))) (Finset.mem_insert_self _ _)
  · intro e he hbad
    obtain ⟨j,hne,rfl⟩ := other_of_card_two e (twoR e he) c (starR e he)
    have hjN : j ∈ N := Finset.mem_biUnion.mpr ⟨{c,j},he,Finset.mem_erase.mpr ⟨hne,by simp⟩⟩
    have hjT := hbad (by simp : j ∈ ({c,j}:E))
    have hjU : j ∈ U := by simpa [hne] using hjT
    exact (Finset.mem_sdiff.mp (hU hjU)).2 (Finset.mem_insert_of_mem hjN)

lemma star_rounding (B R : Graph) (c : V) (count : B.card+R.card≤6)
    (twoB : ∀ e∈B,e.card=2) (twoR : ∀ e∈R,e.card=2) (starB : ∀ e∈B,c∈e) (starR : ∀ e∈R,c∈e) :
    ∃ T:E,T.card=3 ∧ Good B R T := by
  by_cases h : R.card≤3
  · exact star_red_rounding B R c h twoR starB starR
  · obtain ⟨T,ht,hg⟩ := star_red_rounding R B c (by omega) twoB starR starB
    exact ⟨Tᶜ,by rw [Finset.card_compl,ht]; decide,potential_duality B R T hg⟩

lemma two_disjoint_edges (B R : Graph) (count : B.card+R.card=6)
    (hcB : ∀ e∈B,e.card=2) (hcR : ∀ e∈R,e.card=2)
    (bad : ¬∃ T:E,T.card=3 ∧ Good B R T) (rank : PubLean03.BalancedKernelZero B R) :
    ∃ e∈B∪R, ∃ f∈B∪R, Disjoint e f := by
  let G := B∪R
  have two : ∀ e∈G,e.card=2 := by
    intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact hcB e h
    · exact hcR e h
  have hne : G.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hb : B=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro e he'
      have hg : e∈G := Finset.mem_union_left _ he'
      rw [he] at hg; exact Finset.not_mem_empty _ hg
    have hr : R=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro e he'
      have hg : e∈G := Finset.mem_union_right _ he'
      rw [he] at hg; exact Finset.not_mem_empty _ hg
    simp [hb,hr] at count
  classical
  by_contra! hno
  rcases intersecting_family G hne two hno with ⟨c,hs⟩|⟨L,hL,hsub⟩
  · exact bad (star_rounding B R c count.le hcB hcR
      (fun e he=>hs e (Finset.mem_union_left _ he)) (fun e he=>hs e (Finset.mem_union_right _ he)))
  · have hcard : (Lᶜ).card=3 := by simp [Finset.card_compl,hL]
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1<Lᶜ.card by omega)
    have hblock (v:V) (hv:v∈Lᶜ) : PubLean03.BipBlock B R {v} ∅ := by
      refine ⟨by simp,by simp,?_⟩
      intro e he
      left
      rw [Finset.union_empty,Finset.disjoint_left]
      intro j hj hjs
      simp at hjs
      subst j
      exact Finset.mem_compl.mp hv (hsub e he hj)
    have hd : Disjoint (({a}:E)∪∅) (({b}:E)∪∅) := by simpa using Ne.symm hab
    exact (PubLean03.no_two_bip_blocks B R rank {a} ∅ {b} ∅ (hblock a ha) (hblock b hb)) hd

/-- The selected matching edges can be renamed to the two canonical pairs. -/
lemma normalize_two_edges (e f : E) (he : e.card=2) (hf : f.card=2) (hd : Disjoint e f) :
    ∃ p : Equiv.Perm V, e.map p.toEmbedding = ({0,1}:E) ∧ f.map p.toEmbedding = ({2,3}:E) := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp he
  obtain ⟨c,d,hcd,rfl⟩ := Finset.card_eq_two.mp hf
  have hc : (({a,b}:E) ∪ {c,d}).card = 4 := by rw [Finset.card_union_of_disjoint hd,Finset.card_pair hab,Finset.card_pair hcd]
  have hcomp : (({a,b}:E) ∪ {c,d})ᶜ.card=2 := by rw [Finset.card_compl,hc]; decide
  obtain ⟨u,v,huv,heq⟩ := Finset.card_eq_two.mp hcomp
  have hu : u ∈ (({a,b}:E)∪{c,d})ᶜ := by rw [heq]; simp
  have hv : v ∈ (({a,b}:E)∪{c,d})ᶜ := by rw [heq]; simp
  simp at hu hv
  have hac : a≠c := fun eq => (Finset.disjoint_left.mp hd) (by simp : a∈({a,b}:E)) (by simp [eq] : a∈({c,d}:E))
  have had : a≠d := fun eq => (Finset.disjoint_left.mp hd) (by simp : a∈({a,b}:E)) (by simp [eq] : a∈({c,d}:E))
  have hbc : b≠c := fun eq => (Finset.disjoint_left.mp hd) (by simp : b∈({a,b}:E)) (by simp [eq] : b∈({c,d}:E))
  have hbd : b≠d := fun eq => (Finset.disjoint_left.mp hd) (by simp : b∈({a,b}:E)) (by simp [eq] : b∈({c,d}:E))
  let w : V→V := ![a,b,c,d,u,v]
  have inj : Function.Injective w := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [w] at eq ⊢ <;> aesop
  let p : Equiv.Perm V := Equiv.ofBijective w (Finite.injective_iff_bijective.mp inj)
  let inv : Equiv.Perm V := p.symm
  have h0 : inv a=0 := by change p.symm (p 0)=0; exact p.symm_apply_apply 0
  have h1 : inv b=1 := by change p.symm (p 1)=1; exact p.symm_apply_apply 1
  have h2 : inv c=2 := by change p.symm (p 2)=2; exact p.symm_apply_apply 2
  have h3 : inv d=3 := by change p.symm (p 3)=3; exact p.symm_apply_apply 3
  exact ⟨inv,by simp [h0,h1],by simp [h2,h3]⟩

end PubLean02
