import PubLean04Profiles
import PubLean04Rank

namespace PubLean02
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def dominoPool : Finset (Finset E) := {{{1,3,4},{1,3,5}},{{1,2,4},{1,2,5}},{{1,2,5},{1,3,5}},{{1,2,4},{1,3,4}},{{0,3,4},{0,3,5}},{{0,2,4},{0,2,5}},{{0,2,5},{0,3,5}},{{0,2,4},{0,3,4}},{{0,3,5},{1,3,5}},{{0,3,4},{1,3,4}},{{0,2,5},{1,2,5}},{{0,2,4},{1,2,4}}}

def cubeTilings : Finset (Finset (Finset E)) := {{{{1,3,4},{1,3,5}},{{1,2,4},{1,2,5}},{{0,3,4},{0,3,5}},{{0,2,4},{0,2,5}}},{{{1,3,4},{1,3,5}},{{1,2,4},{1,2,5}},{{0,2,5},{0,3,5}},{{0,2,4},{0,3,4}}},{{{1,3,4},{1,3,5}},{{0,3,4},{0,3,5}},{{0,2,5},{1,2,5}},{{0,2,4},{1,2,4}}},{{{1,2,4},{1,2,5}},{{0,2,4},{0,2,5}},{{0,3,5},{1,3,5}},{{0,3,4},{1,3,4}}},{{{1,2,5},{1,3,5}},{{1,2,4},{1,3,4}},{{0,3,4},{0,3,5}},{{0,2,4},{0,2,5}}},{{{1,2,5},{1,3,5}},{{1,2,4},{1,3,4}},{{0,2,5},{0,3,5}},{{0,2,4},{0,3,4}}},{{{1,2,5},{1,3,5}},{{0,2,5},{0,3,5}},{{0,3,4},{1,3,4}},{{0,2,4},{1,2,4}}},{{{1,2,4},{1,3,4}},{{0,2,4},{0,3,4}},{{0,3,5},{1,3,5}},{{0,2,5},{1,2,5}}},{{{0,3,5},{1,3,5}},{{0,3,4},{1,3,4}},{{0,2,5},{1,2,5}},{{0,2,4},{1,2,4}}}}

def colorOptions (d : Finset E) : Finset Colored :=
  if d = {{1,3,4},{1,3,5}} then {(true,{0,2}),(false,{1,3})}
  else if d = {{1,2,4},{1,2,5}} then {(true,{0,3}),(false,{1,2})}
  else if d = {{1,2,5},{1,3,5}} then {(true,{0,4}),(false,{1,5})}
  else if d = {{1,2,4},{1,3,4}} then {(true,{0,5}),(false,{1,4})}
  else if d = {{0,3,4},{0,3,5}} then {(true,{1,2}),(false,{0,3})}
  else if d = {{0,2,4},{0,2,5}} then {(true,{1,3}),(false,{0,2})}
  else if d = {{0,2,5},{0,3,5}} then {(true,{1,4}),(false,{0,5})}
  else if d = {{0,2,4},{0,3,4}} then {(true,{1,5}),(false,{0,4})}
  else if d = {{0,3,5},{1,3,5}} then {(true,{2,4}),(false,{3,5})}
  else if d = {{0,3,4},{1,3,4}} then {(true,{2,5}),(false,{3,4})}
  else if d = {{0,2,5},{1,2,5}} then {(true,{3,4}),(false,{2,5})}
  else if d = {{0,2,4},{1,2,4}} then {(true,{3,5}),(false,{2,4})}
  else ∅

def colorSets (D : Finset (Finset E)) : Finset (Finset Colored) :=
  ((D.biUnion colorOptions).powersetCard 4).filter (fun S => S.image badTagged = D)

def localPool : Finset (Finset Colored) := cubeTilings.biUnion colorSets

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma domino_pool_card : dominoPool.card = 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma domino_pool_complete : ∀ a : Colored, a.2.card = 2 → (badTagged a).card = 2 → badTagged a ∈ dominoPool := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma color_options_complete : ∀ a : Colored, a.2.card = 2 → (badTagged a).card = 2 → a ∈ colorOptions (badTagged a) := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cube_tiling_count : cubeTilings.card = 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cube_tilings_exact : (dominoPool.powersetCard 4).filter (fun D => D.biUnion id = transversals) = cubeTilings := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma two_colors_per_domino : ∀ a : Colored, a.2.card=2 → (badTagged a).card=2 → (colorOptions (badTagged a)).card=2 := by decide

lemma local_remaining_in_pool (B R : Graph)
    (hcB : ∀ e ∈ B, e.card = 2) (hcR : ∀ e ∈ R, e.card = 2)
    (count : B.card + R.card ≤ 6) (pm : selectedTwo ⊆ B ∪ R)
    (bad : ¬∃ T : E, T.card = 3 ∧ Good B R T) : remaining B R ∈ localPool := by
  obtain ⟨hc,hs,hp,heq⟩ := four_domino_paving B R hcB hcR count pm bad
  let rest := remaining B R
  let D := rest.image badTagged
  have edges : ∀ a ∈ rest, a.2.card = 2 := by
    intro a ha
    rcases (remaining_mem B R a).mp ha with ⟨_,h,_⟩|⟨_,h,_⟩
    · exact hcB _ h
    · exact hcR _ h
  have hDcard : D.card = 4 := by
    unfold D
    rw [Finset.card_image_of_injOn, hc]
    intro a ha b hb he
    by_contra hn
    have hd := hp a ha b hb hn
    rw [he] at hd
    have hnonempty : (badTagged b).Nonempty := Finset.card_pos.mp (by rw [hs b hb]; decide)
    obtain ⟨T,hT⟩ := hnonempty
    exact (Finset.disjoint_left.mp hd) hT hT
  have hDsub : D ⊆ dominoPool := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
    exact domino_pool_complete a (edges a ha) (hs a ha)
  have hDcover : D.biUnion id = transversals := by
    rw [←heq]
    ext T
    simp only [D,Finset.mem_biUnion,Finset.mem_image,id_eq]
    constructor
    · rintro ⟨d,⟨a,ha,rfl⟩,ht⟩
      exact ⟨a,ha,ht⟩
    · rintro ⟨a,ha,ht⟩
      exact ⟨badTagged a,⟨a,ha,rfl⟩,ht⟩
  have hD : D ∈ cubeTilings := by
    rw [←cube_tilings_exact]
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hDsub,hDcard⟩,hDcover⟩
  have hrsub : rest ⊆ D.biUnion colorOptions := by
    intro a ha
    refine Finset.mem_biUnion.mpr ⟨badTagged a,Finset.mem_image_of_mem _ ha,?_⟩
    exact color_options_complete a (edges a ha) (hs a ha)
  exact Finset.mem_biUnion.mpr ⟨D,hD,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hrsub,hc⟩,rfl⟩⟩

-- Four choices of colours on the two mandatory matched pairs.
def baseChoices : Finset (Finset Colored) :=
  {{(true,{0,1}),(true,{2,3})}, {(true,{0,1}),(false,{2,3})},
   {(false,{0,1}),(true,{2,3})}, {(false,{0,1}),(false,{2,3})}}

def colored (B R : Graph) : Finset Colored := (B.image (fun e => (true,e))) ∪ (R.image (fun e => (false,e)))
def baseColored (B R : Graph) := colored (B ∩ selectedTwo) (R ∩ selectedTwo)

def localGraphPool : Finset (Finset Colored) := baseChoices.biUnion (fun base => localPool.image (fun rest => base ∪ rest))

lemma colored_mem (a : Colored) (B R : Graph) : a ∈ colored B R ↔
    (a.1 = true ∧ a.2 ∈ B) ∨ (a.1 = false ∧ a.2 ∈ R) := by
  rcases a with ⟨c,e⟩
  cases c <;> simp [colored,Finset.mem_image]

lemma colored_card (B R : Graph) : (colored B R).card = B.card + R.card := by
  unfold colored
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective,Finset.card_image_of_injective]
    all_goals intro a b h; exact (Prod.mk.inj h).2
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp hb
    simp at eq

lemma base_card_le_two (B R : Graph) (count : B.card+R.card≤6) (hc : (remaining B R).card=4) :
    (baseColored B R).card ≤ 2 := by
  unfold baseColored
  rw [colored_card]
  have h1 := Finset.card_sdiff_add_card_inter B selectedTwo
  have h2 := Finset.card_sdiff_add_card_inter R selectedTwo
  rw [remaining_card] at hc
  omega

lemma base_in_choices (B R : Graph) (hcard : (baseColored B R).card ≤ 2) (pm : selectedTwo ⊆ B∪R) :
    baseColored B R ∈ baseChoices := by
  have hfirst : (true,({0,1}:E)) ∈ baseColored B R ∨ (false,({0,1}:E)) ∈ baseColored B R := by
    rcases Finset.mem_union.mp (pm (by decide : ({0,1}:E) ∈ selectedTwo)) with h|h
    · left; apply (colored_mem _ _ _).mpr; left; exact ⟨rfl,Finset.mem_inter.mpr ⟨h,by decide⟩⟩
    · right; apply (colored_mem _ _ _).mpr; right; exact ⟨rfl,Finset.mem_inter.mpr ⟨h,by decide⟩⟩
  have hsecond : (true,({2,3}:E)) ∈ baseColored B R ∨ (false,({2,3}:E)) ∈ baseColored B R := by
    rcases Finset.mem_union.mp (pm (by decide : ({2,3}:E) ∈ selectedTwo)) with h|h
    · left; apply (colored_mem _ _ _).mpr; left; exact ⟨rfl,Finset.mem_inter.mpr ⟨h,by decide⟩⟩
    · right; apply (colored_mem _ _ _).mpr; right; exact ⟨rfl,Finset.mem_inter.mpr ⟨h,by decide⟩⟩
  rcases hfirst with h1|h1 <;> rcases hsecond with h2|h2
  · have sub : ({(true,({0,1}:E)),(true,({2,3}:E))} : Finset Colored) ⊆ baseColored B R := by
      exact Finset.insert_subset_iff.mpr ⟨h1,Finset.singleton_subset_iff.mpr h2⟩
    have eq := Finset.eq_of_subset_of_card_le sub (hcard.trans (by decide))
    rw [←eq]; decide
  · have sub : ({(true,({0,1}:E)),(false,({2,3}:E))} : Finset Colored) ⊆ baseColored B R := by
      exact Finset.insert_subset_iff.mpr ⟨h1,Finset.singleton_subset_iff.mpr h2⟩
    have eq := Finset.eq_of_subset_of_card_le sub (hcard.trans (by decide))
    rw [←eq]; decide
  · have sub : ({(false,({0,1}:E)),(true,({2,3}:E))} : Finset Colored) ⊆ baseColored B R := by
      exact Finset.insert_subset_iff.mpr ⟨h1,Finset.singleton_subset_iff.mpr h2⟩
    have eq := Finset.eq_of_subset_of_card_le sub (hcard.trans (by decide))
    rw [←eq]; decide
  · have sub : ({(false,({0,1}:E)),(false,({2,3}:E))} : Finset Colored) ⊆ baseColored B R := by
      exact Finset.insert_subset_iff.mpr ⟨h1,Finset.singleton_subset_iff.mpr h2⟩
    have eq := Finset.eq_of_subset_of_card_le sub (hcard.trans (by decide))
    rw [←eq]; decide

lemma base_remaining_union (B R : Graph) : baseColored B R ∪ remaining B R = colored B R := by
  ext a
  simp only [Finset.mem_union,remaining_mem,colored_mem,baseColored,Finset.mem_inter]
  tauto

/-- A genuine local finite reduction, obtained from the analytical paving
condition, with both chosen matching edges still marked. -/
theorem normalized_in_local_graph_pool (B R : Graph)
    (hcB : ∀ e∈B, e.card=2) (hcR : ∀ e∈R, e.card=2)
    (count : B.card+R.card≤6) (pm : selectedTwo ⊆ B∪R)
    (bad : ¬∃ T : E, T.card=3 ∧ Good B R T) : colored B R ∈ localGraphPool := by
  have hc := (four_domino_paving B R hcB hcR count pm bad).1
  have her := local_remaining_in_pool B R hcB hcR count pm bad
  have hb := base_in_choices B R (base_card_le_two B R count hc) pm
  refine Finset.mem_biUnion.mpr ⟨baseColored B R,hb,?_⟩
  exact Finset.mem_image.mpr ⟨remaining B R,her,base_remaining_union B R⟩


end PubLean02
