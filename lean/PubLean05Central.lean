import PubLean05CentralGraph
import PubLean05Cover
import PubLean03

namespace PubLean05
open Finset
open scoped BigOperators
abbrev V := Fin 6
abbrev E := Finset V
abbrev Row := PubLean03.Row
abbrev System := PubLean03.System

def allTrip : Finset E := univ.filter (fun T=>T.card=3)
def Rejects (r:Row) : Prop := ∃ T:E,T.card=3 ∧ ¬PubLean03.RowGood T r
instance (r:Row) : Decidable (Rejects r) := by unfold Rejects; infer_instance

lemma useful_of_lt_three (x:V→ℚ) (hx:Strict x) (total:mass x univ<3) (r:Row)
    (feas:(r.2:ℚ)≤mass x r.1) (rejected:Rejects r) : PubLean03.Useful r := by
  obtain ⟨T,ht,hbad⟩ := rejected
  have hbad' : ¬r.2≤(T∩r.1).card := hbad
  have hbpos : 0<r.2 := by omega
  have hn : r.1.Nonempty := by
    by_cases h:r.1.Nonempty
    · exact h
    · have he := not_nonempty_iff_eq_empty.mp h
      rw [he] at feas
      simp [mass] at feas
      have hh : (r.2:ℚ)>0 := by exact_mod_cast hbpos
      linarith
  have hbcard : r.2<r.1.card := by exact_mod_cast lt_of_le_of_lt feas (mass_lt_card x (fun i=>(hx i).2) _ hn)
  have hmassle := mass_mono x (fun i=>(hx i).1.le) (subset_univ r.1)
  have hblt : r.2<3 := by exact_mod_cast (lt_of_le_of_lt (feas.trans hmassle) total)
  have hunion : (T∪r.1).card≤6 := by simpa using card_le_univ (T∪r.1)
  have hcard := card_union_add_card_inter T r.1
  unfold PubLean03.Useful
  omega

lemma high_row_rounds_lt (x:V→ℚ) (hx:Strict x) (total:mass x univ<3) (A:System)
    (feas:∀ r∈A,(r.2:ℚ)≤mass x r.1) (useful:∀ r∈A,PubLean03.Useful r)
    (S:E) (hS:S.card=3) (hs:(S,2)∈A) :
    PubLean03.Admissible A S := by
  intro r hr
  have hfs := feas (S,2) hs
  change (2:ℚ)≤mass x S at hfs
  have hfr := feas r hr
  have hmass : mass x (S∪r.1)+mass x (S∩r.1)=mass x S+mass x r.1 :=
    PubLean03.mass_union_inter x S r.1
  have hu := mass_mono x (fun i=>(hx i).1.le) (subset_univ (S∪r.1))
  by_contra hb
  have hb' : (S∩r.1).card<r.2 := Nat.lt_of_not_ge hb
  rcases useful r hr with h|h
  · have hb0 : (S∩r.1).card=0 := by omega
    have hz : mass x (S∩r.1)=0 := by rw [card_eq_zero.mp hb0]; simp [mass]
    rw [hz,add_zero] at hmass
    have hrs : (r.2:ℚ)=1 := by exact_mod_cast h.1
    rw [hrs] at hfr
    linarith only [hfs,hfr,hu,hmass,total]
  · have hb1 : (S∩r.1).card≤1 := by omega
    have hm : mass x (S∩r.1)<1 := PubLean03.mass_inter_small x hx S r.1 hb1
    have hrs : (r.2:ℚ)=2 := by exact_mod_cast h.1
    rw [hrs] at hfr
    linarith only [hfs,hfr,hu,hmass,hm,total]

def BRows (A:System) := A.filter (fun r=>r.2=1 ∧ r.1.card=2)
def RRows (A:System) := A.filter (fun r=>r.2=2 ∧ r.1.card=4)
def LRows (A:System) := A.filter (fun r=>r.2=1 ∧ r.1.card=3)
def blue (A:System) : Finset E := (BRows A).image Prod.fst
def red (A:System) : Finset E := (RRows A).image (fun r=>r.1ᶜ)
def low (A:System) : Finset E := (LRows A).image Prod.fst
def LowOrEdge (r:Row) : Prop :=
  (r.2=1 ∧ r.1.card=2) ∨ (r.2=2 ∧ r.1.card=4) ∨ (r.2=1 ∧ r.1.card=3)

lemma blue_card2 (A:System) (e:E) (he:e∈blue A) : e.card=2 := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he; exact (mem_filter.mp hr).2.2
lemma red_card2 (A:System) (e:E) (he:e∈red A) : e.card=2 := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he; rw [card_compl,(mem_filter.mp hr).2.2]; decide
lemma low_card3 (A:System) (e:E) (he:e∈low A) : e.card=3 := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he; exact (mem_filter.mp hr).2.2

lemma row_parts_budget (A:System) (bound:A.card≤6) :
    (blue A).card+(red A).card+(low A).card≤6 := by
  have hB := card_image_le (s:=BRows A) (f:=Prod.fst)
  have hR := card_image_le (s:=RRows A) (f:=fun r:Row=>r.1ᶜ)
  have hL := card_image_le (s:=LRows A) (f:=Prod.fst)
  have hdBR : Disjoint (BRows A) (RRows A) := by
    apply disjoint_left.mpr
    intro r hb hr
    have h1 := (mem_filter.mp hb).2.1
    have h2 := (mem_filter.mp hr).2.1
    omega
  have hdBL : Disjoint (BRows A) (LRows A) := by
    apply disjoint_left.mpr
    intro r hb hl
    have h1 := (mem_filter.mp hb).2.2
    have h2 := (mem_filter.mp hl).2.2
    omega
  have hdRL : Disjoint (RRows A) (LRows A) := by
    apply disjoint_left.mpr
    intro r hr hl
    have h1 := (mem_filter.mp hr).2.1
    have h2 := (mem_filter.mp hl).2.1
    omega
  have hsub : BRows A∪RRows A∪LRows A⊆A :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have h := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdBL,hdRL⟩),card_union_of_disjoint hdBR] at h
  change (blue A).card≤(BRows A).card at hB
  change (red A).card≤(RRows A).card at hR
  change (low A).card≤(LRows A).card at hL
  omega

def bannedB (e:E) := allTrip.filter (fun T=>e⊆Tᶜ)
def bannedR (e:E) := allTrip.filter (fun T=>e⊆T)
set_option maxRecDepth 2000 in
lemma allTrip_card : allTrip.card=20 := by decide
set_option maxRecDepth 2000 in
lemma bannedB_card : ∀ e:E,e.card=2 → (bannedB e).card≤4 := by decide
set_option maxRecDepth 2000 in
lemma bannedR_card : ∀ e:E,e.card=2 → (bannedR e).card≤4 := by decide

lemma blue_good (T e:E) (h:¬e⊆Tᶜ) : PubLean03.RowGood T (e,1) := by
  change 1≤(T∩e).card
  by_contra hn
  have he : T∩e=∅ := card_eq_zero.mp (by omega)
  apply h
  intro i hi
  apply mem_compl.mpr
  intro ht
  have hh := mem_inter.mpr ⟨ht,hi⟩
  rw [he] at hh
  exact not_mem_empty _ hh

lemma red_good (T e:E) (ht:T.card=3) (he:e.card=2) (h:¬e⊆T) :
    PubLean03.RowGood T (eᶜ,2) := by
  have hi : (T∩e).card≤1 := by
    by_contra hn
    have hs : (T∩e).card≤e.card := card_le_card inter_subset_right
    have eq : T∩e=e := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact h (by rw [←eq];exact inter_subset_left)
  have hsum : (T∩eᶜ).card+(T∩e).card=T.card := by
    rw [←sdiff_eq_inter_compl,card_sdiff_add_card_inter]
  change 2≤(T∩eᶜ).card
  omega
lemma low_good (T e:E) (ht:T.card=3) (he:e.card=3) (h:T≠eᶜ) :
    PubLean03.RowGood T (e,1) := by
  change 1≤(T∩e).card
  by_contra hn
  have hem : T∩e=∅ := card_eq_zero.mp (by omega)
  have hs : T⊆eᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro hj
    have hh := mem_inter.mpr ⟨hi,hj⟩
    rw [hem] at hh
    exact not_mem_empty _ hh
  exact h (eq_of_subset_of_card_le hs (by rw [card_compl,ht,he];decide))

lemma admissible_from_colors (A:System) (types:∀ r∈A,LowOrEdge r)
    (T:E) (ht:T.card=3) (hg:PubLean02.Good (blue A) (red A) T)
    (hl:∀ e∈low A,T≠eᶜ) : PubLean03.Admissible A T := by
  rintro ⟨e,k⟩ hr
  rcases types (e,k) hr with h|h|h
  · change k=1 ∧ e.card=2 at h
    rw [h.1]
    exact blue_good T e (hg.1 e (mem_image.mpr ⟨(e,k),mem_filter.mpr ⟨hr,h⟩,rfl⟩))
  · change k=2 ∧ e.card=4 at h
    rw [h.1]
    have hc : eᶜ.card=2 := by rw [card_compl,h.2];decide
    have hh := red_good T eᶜ ht hc (hg.2 eᶜ (mem_image.mpr ⟨(e,k),mem_filter.mpr ⟨hr,h⟩,rfl⟩))
    simpa using hh
  · change k=1 ∧ e.card=3 at h
    rw [h.1]
    exact low_good T e ht h.2 (hl e (mem_image.mpr ⟨(e,k),mem_filter.mpr ⟨hr,h⟩,rfl⟩))

lemma color_cover_count (A:System) (types:∀ r∈A,LowOrEdge r)
    (bad:PubLean03.NoTriplet A) :
    20≤4*((blue A).card+(red A).card)+(low A).card := by
  classical
  let B:=blue A; let R:=red A; let L:=low A
  have hcov : allTrip⊆B.biUnion bannedB∪R.biUnion bannedR∪L.image (fun e=>eᶜ) := by
    intro T ht
    have ht3 := (mem_filter.mp ht).2
    by_contra hn
    have hg : PubLean02.Good B R T := by
      refine ⟨?_,?_⟩
      · intro e he h
        exact hn (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨ht,h⟩⟩)))
      · intro e he h
        exact hn (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨ht,h⟩⟩)))
    have hl : ∀ e∈L,T≠eᶜ := by
      intro e he h
      exact hn (mem_union_right _ (mem_image.mpr ⟨e,he,h.symm⟩))
    exact bad ⟨T,ht3,admissible_from_colors A types T ht3 hg hl⟩
  have h1 := card_le_card hcov
  rw [allTrip_card] at h1
  have h2 := card_union_le (B.biUnion bannedB∪R.biUnion bannedR) (L.image (fun e=>eᶜ))
  have h3 := card_union_le (B.biUnion bannedB) (R.biUnion bannedR)
  have hb := card_biUnion_le_card_mul B bannedB 4 (fun e he=>bannedB_card e (blue_card2 A e he))
  have hr := card_biUnion_le_card_mul R bannedR 4 (fun e he=>bannedR_card e (red_card2 A e he))
  have hl := card_image_le (s:=L) (f:=fun e=>eᶜ)
  change 20≤4*(B.card+R.card)+L.card
  omega

lemma strict_color_compatible (A:System) (x:V→ℚ)
    (total:mass x univ=3) (feas:∀ r∈A,(r.2:ℚ)<mass x r.1) :
    PubLean02.Compatible (fun i=>x i-1/2) (blue A) (red A) := by
  constructor
  · intro e he
    have hc := blue_card2 A e he
    refine ⟨hc,?_⟩
    obtain ⟨r,hr,heq⟩ := mem_image.mp he
    have h := feas r (mem_filter.mp hr).1
    have hb := (mem_filter.mp hr).2.1
    rw [hb] at h
    rw [←heq] at hc ⊢
    rw [sum_sub_distrib]
    simp [mass, hc] at h ⊢
    linarith
  · intro e he
    have hc := red_card2 A e he
    refine ⟨hc,?_⟩
    obtain ⟨r,hr,heq⟩ := mem_image.mp he
    have h := feas r (mem_filter.mp hr).1
    have hb := (mem_filter.mp hr).2.1
    rw [hb] at h
    rw [←heq] at hc ⊢
    rw [sum_sub_distrib]
    simp only [sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat]
    change mass x r.1ᶜ-2*(1/2)<0
    rw [mass_compl,total]
    norm_num at h ⊢
    linarith

theorem central_noninteger_rounding (A:System) (x:V→ℚ) (hx:Strict x)
    (bound:A.card≤6) (total:mass x univ<3) (feas:∀ r∈A,(r.2:ℚ)≤mass x r.1) :
    ∃ T:E,T.card=3 ∧ PubLean03.Admissible A T := by
  classical
  let S:=A.filter Rejects
  have hsub : S⊆A := filter_subset _ _
  have hsfeas : ∀ r∈S,(r.2:ℚ)≤mass x r.1 := fun r hr=>feas r (hsub hr)
  have hsuse : ∀ r∈S,PubLean03.Useful r :=
    fun r hr=>useful_of_lt_three x hx total r (hsfeas r hr) (mem_filter.mp hr).2
  have extend (T:E) (ht:T.card=3) (hg:PubLean03.Admissible S T) : PubLean03.Admissible A T := by
    intro r hr
    by_cases hh:Rejects r
    · exact hg r (mem_filter.mpr ⟨hr,hh⟩)
    · by_contra hn; exact hh ⟨T,ht,hn⟩
  by_contra bad
  have hsbad : PubLean03.NoTriplet S := fun h=>by obtain ⟨T,ht,hg⟩ := h; exact bad ⟨T,ht,extend T ht hg⟩
  have htypes (r:Row) (hr:r∈S) : LowOrEdge r := by
    rcases hsuse r hr with h|h
    · rcases h.2 with he|he
      · exact Or.inl ⟨h.1,he⟩
      · exact Or.inr (Or.inr ⟨h.1,he⟩)
    · rcases h.2 with he|he
      · exfalso
        have hmem : (r.1,2)∈S := by simpa [←h.1] using hr
        exact hsbad ⟨r.1,he,high_row_rounds_lt x hx total S hsfeas hsuse r.1 he hmem⟩
      · exact Or.inr (Or.inl ⟨h.1,he⟩)
  have hbudget := row_parts_budget S ((card_le_card hsub).trans bound)
  have hcov := color_cover_count S htypes hsbad
  have hlow : (low S).card≤1 := by omega
  let z := interpolate x 3
  have hzsum := interpolated_mass x 3 total.le (by decide)
  have hsstrict (r:Row) (hr:r∈S) : (r.2:ℚ)<mass z r.1 := by
    have hn : r.1.Nonempty := by
      rcases htypes r hr with h|h|h <;> apply card_pos.mp <;> rw [h.2] <;> decide
    exact lt_of_le_of_lt (hsfeas r hr) (strict_row_after_interpolation x 3 hx total (by decide) r.1 hn)
  have compat := strict_color_compatible S z hzsum hsstrict
  have hdis : Disjoint (blue S) (red S) := by
    apply disjoint_left.mpr
    intro e hb hr
    linarith [(compat.1 e hb).2,(compat.2 e hr).2]
  by_cases hem:low S=∅
  · let d:V→ℚ := fun i=>z i-1/2
    have hzero : (∑ i,d i)=0 := by
      unfold d
      rw [sum_sub_distrib]
      simp [mass] at hzsum
      rw [hzsum]; norm_num
    obtain ⟨T,ht,hg⟩ := PubLean02.potential_rounding d hzero _ _ compat (by omega)
    exact hsbad ⟨T,ht,admissible_from_colors S htypes T ht hg (by simp [hem])⟩
  · have hc : (low S).card=1 := by have :=card_pos.mpr (nonempty_iff_ne_empty.mpr hem);omega
    have hcount : (blue S).card+(red S).card=5 := by omega
    obtain ⟨F,hF⟩ := card_eq_one.mp hc
    obtain ⟨T,ht,hg,hn⟩ := PubLean02.five_edges_avoid _ _ (blue_card2 S) (red_card2 S) hcount hdis Fᶜ
    exact hsbad ⟨T,ht,admissible_from_colors S htypes T ht hg (by intro e he; rw [hF] at he; simpa [mem_singleton.mp he] using hn)⟩
end PubLean05
