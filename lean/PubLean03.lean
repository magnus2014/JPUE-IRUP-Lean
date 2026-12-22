import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic
import PubLean03Count
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PubLean03
open Finset
abbrev V := Fin 6
abbrev E := Finset V
abbrev Row := E × ℕ
abbrev System := Finset Row

def mass (x : V → ℚ) (s : E) : ℚ := ∑ i ∈ s, x i

def RowGood (T : E) (r : Row) : Prop := r.2 ≤ (T ∩ r.1).card
instance (T : E) (r : Row) : Decidable (RowGood T r) := inferInstanceAs (Decidable (r.2 ≤ (T ∩ r.1).card))

def Admissible (A : System) (T : E) : Prop := ∀ r ∈ A, RowGood T r

def Tight (x : V → ℚ) (A : System) : Prop := ∀ r ∈ A, mass x r.1 = (r.2 : ℚ)

def Useful (r : Row) : Prop :=
  (r.2 = 1 ∧ (r.1.card = 2 ∨ r.1.card = 3)) ∨
  (r.2 = 2 ∧ (r.1.card = 3 ∨ r.1.card = 4))

def TwoPairsForbidden (A : System) : Prop :=
  ∀ S U : E, (S,2) ∈ A → (Sᶜ,1) ∈ A → (U,2) ∈ A → (Uᶜ,1) ∈ A → S = U

def NoTriplet (A : System) : Prop := ¬ ∃ T : E, T.card = 3 ∧ Admissible A T

def Strict (x : V → ℚ) : Prop := ∀ i, 0 < x i ∧ x i < 1

def UniqueSolution (A : System) (x : V → ℚ) : Prop := ∀ y, Tight y A → y = x

lemma mass_mono (x : V → ℚ) (hx : Strict x) {s t : E} (h : s ⊆ t) : mass x s ≤ mass x t := by
  unfold mass
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => le_of_lt (hx i).1)

lemma mass_compl (x : V → ℚ) (total : mass x univ = 3) (s : E) : mass x sᶜ = 3 - mass x s := by
  have h := Finset.sum_add_sum_compl s x
  change mass x s + mass x sᶜ = mass x univ at h
  linarith

lemma mass_lt_card (x : V → ℚ) (hx : Strict x) (s : E) (hs : s.Nonempty) : mass x s < (s.card : ℚ) := by
  calc
    mass x s < ∑ _i ∈ s, (1 : ℚ) := Finset.sum_lt_sum_of_nonempty hs (fun i _ => (hx i).2)
    _ = _ := by simp

lemma mass_inter_small (x : V → ℚ) (hx : Strict x) (s t : E) (hc : (s ∩ t).card ≤ 1) : mass x (s ∩ t) < 1 := by
  by_cases hn : (s ∩ t).Nonempty
  · have hh := mass_lt_card x hx _ hn
    have hc' : ((s ∩ t).card : ℚ) ≤ 1 := by exact_mod_cast hc
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp [mass]

lemma mass_union_inter (x : V → ℚ) (s t : E) : mass x (s ∪ t) + mass x (s ∩ t) = mass x s + mass x t := by
  exact Finset.sum_union_inter

lemma mass_injective_subset (x : V → ℚ) (hx : Strict x) {s t : E} (sub : s ⊆ t)
    (eq : mass x s = mass x t) : s = t := by
  by_contra hn
  have hex : ∃ i ∈ t, i ∉ s := by
    by_contra! h
    exact hn (subset_antisymm sub h)
  obtain ⟨i,hit,his⟩ := hex
  have hlt : mass x s < mass x t := by
    unfold mass
    exact Finset.sum_lt_sum_of_subset sub hit his (hx i).1 (fun j _ _ => le_of_lt (hx j).1)
  exact (ne_of_lt hlt) eq

lemma high_forces_low (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (A : System) (tight : Tight x A) (useful : ∀ r ∈ A, Useful r)
    (bad : NoTriplet A) (S : E) (hs : S.card = 3) (high : (S,2) ∈ A) : (Sᶜ,1) ∈ A := by
  have hmass : mass x S = 2 := by simpa [Tight] using tight (S,2) high
  by_contra missing
  apply bad
  refine ⟨S,hs,?_⟩
  intro r hr
  have hrow := tight r hr
  have htype := useful r hr
  rcases htype with ⟨h1,_⟩|⟨h2,_⟩
  · change r.2 ≤ (S ∩ r.1).card
    rw [h1]
    by_contra hn
    have ieq : S ∩ r.1 = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub : r.1 ⊆ Sᶜ := by
      intro i hi
      simp only [Finset.mem_compl]
      intro hiS
      have : i ∈ S ∩ r.1 := Finset.mem_inter.mpr ⟨hiS,hi⟩
      rw [ieq] at this
      exact Finset.not_mem_empty i this
    have hcomp := mass_compl x total S
    have hrmass : mass x r.1 = 1 := by simpa [Tight,h1] using hrow
    have eq := mass_injective_subset x hx hsub (by linarith)
    have er : r = (Sᶜ,1) := Prod.ext eq h1
    exact missing (er ▸ hr)
  · change r.2 ≤ (S ∩ r.1).card
    rw [h2]
    by_contra hn
    have hc : (S ∩ r.1).card ≤ 1 := by omega
    have hsmall := mass_inter_small x hx S r.1 hc
    have hu := mass_mono x hx (show S ∪ r.1 ⊆ univ from Finset.subset_univ _)
    have hsum := mass_union_inter x S r.1
    have hrmass : mass x r.1 = 2 := by simpa [Tight,h2] using hrow
    linarith

lemma low_intersect_two (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (L U : E) (lcard : L.card = 3) (ucard : U.card = 3)
    (hl : mass x L = 1) (hu : mass x U = 1) : 2 ≤ (L ∩ U).card := by
  by_contra hn
  have hc : (L ∩ U).card ≤ 1 := by omega
  have hsum := mass_union_inter x L U
  have hcard := Finset.card_union_add_card_inter L U
  have compcard := Finset.card_compl (L ∪ U)
  have hmass := mass_compl x total (L ∪ U)
  have hnonneg : 0 ≤ mass x (L ∩ U) := Finset.sum_nonneg fun i _ => le_of_lt (hx i).1
  have hsmall : ((L ∪ U)ᶜ).card ≤ 1 := by
    rw [Finset.card_compl]; simp; omega
  have hlt : mass x (L ∪ U)ᶜ < 1 := by
    by_cases h : (L ∪ U)ᶜ.Nonempty
    · have h' := mass_lt_card x hx _ h
      have hc' : (((L ∪ U)ᶜ).card : ℚ) ≤ 1 := by exact_mod_cast hsmall
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp [mass]
  linarith

lemma mass_one_pair_crosses (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (L P : E) (lc : L.card = 3) (pc : P.card = 2)
    (hl : mass x L = 1) (hp : mass x P = 1) : ¬ P ⊆ L ∧ ¬ P ⊆ Lᶜ := by
  constructor
  · intro sub
    have eq := mass_injective_subset x hx sub (by linarith)
    rw [eq,lc] at pc
    omega
  · intro sub
    have hcomp := mass_compl x total L
    have hc := Finset.card_compl L
    simp [lc] at hc
    have hdiff : (Lᶜ \ P).card = 1 := by rw [Finset.card_sdiff sub,hc,pc]
    have hnonempty : (Lᶜ \ P).Nonempty := Finset.card_pos.mp (by omega)
    have hsmall := mass_lt_card x hx _ hnonempty
    have hsum := Finset.sum_sdiff sub (f:=x)
    change mass x (Lᶜ \ P) + mass x P = mass x Lᶜ at hsum
    rw [hdiff] at hsmall
    norm_num at hsmall
    linarith

open PubLean03Count in
lemma row_bad_count (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (L : E) (lc : L.card = 3) (hl : mass x L = 1)
    (r : Row) (hr : mass x r.1 = (r.2 : ℚ)) (useful : Useful r)
    (notHigh : ¬ (r.1.card = 3 ∧ r.2 = 2)) : (PubLean03Count.bads L r.1 r.2).card ≤ 2 := by
  rcases useful with ⟨h1,hc|hc⟩|⟨h2,hc|hc⟩
  · have hm : mass x r.1 = 1 := by simpa [h1] using hr
    have hcross := mass_one_pair_crosses x hx total L _ lc hc hl hm
    rw [h1]
    exact PubLean03Count.blue_bads L _ lc hc hcross.1 hcross.2
  · have hm : mass x r.1 = 1 := by simpa [h1] using hr
    have hi := low_intersect_two x hx total L _ lc hc hl hm
    rw [h1]
    exact le_trans (PubLean03Count.low_bads L _ lc hc hi) (by decide)
  · exact False.elim (notHigh ⟨hc,h2⟩)
  · have hp : (r.1ᶜ).card = 2 := by simp [Finset.card_compl,hc]
    have hm : mass x r.1 = 2 := by simpa [h2] using hr
    have hcomp := mass_compl x total r.1
    have hcross := mass_one_pair_crosses x hx total L _ lc hp hl (by linarith)
    rw [h2]
    exact PubLean03Count.red_bads L _ lc hc hcross.1 hcross.2

lemma row_good_at_low (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (L : E) (lc : L.card = 3) (hl : mass x L = 1)
    (r : Row) (hr : mass x r.1 = (r.2 : ℚ)) (useful : Useful r)
    (notHigh : ¬ (r.1.card = 3 ∧ r.2 = 2)) : RowGood L r := by
  unfold RowGood
  rcases useful with ⟨h1,hc|hc⟩|⟨h2,hc|hc⟩
  · have hm : mass x r.1 = 1 := by simpa [h1] using hr
    have hcross := mass_one_pair_crosses x hx total L _ lc hc hl hm
    rw [h1]
    exact PubLean03Count.blue_good L _ lc hc hcross.1 hcross.2
  · have hm : mass x r.1 = 1 := by simpa [h1] using hr
    have hi := low_intersect_two x hx total L _ lc hc hl hm
    rw [h1]
    omega
  · exact False.elim (notHigh ⟨hc,h2⟩)
  · have hp : (r.1ᶜ).card = 2 := by simp [Finset.card_compl,hc]
    have hm : mass x r.1 = 2 := by simpa [h2] using hr
    have hcomp := mass_compl x total r.1
    have hcross := mass_one_pair_crosses x hx total L _ lc hp hl (by linarith)
    rw [h2]
    exact PubLean03Count.red_good L _ lc hc hcross.1 hcross.2

lemma exclude_high (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (A : System) (acard : A.card = 6) (tight : Tight x A) (useful : ∀ r ∈ A, Useful r)
    (indPair : TwoPairsForbidden A) (bad : NoTriplet A) :
    ∀ S : E, S.card = 3 → (S,2) ∉ A := by
  intro S hs high
  have low := high_forces_low x hx total A tight useful bad S hs high
  have hmass : mass x S = 2 := by simpa [Tight] using tight (S,2) high
  let L : E := Sᶜ
  have lc : L.card = 3 := by simp [L,Finset.card_compl,hs]
  have hl : mass x L = 1 := by dsimp [L]; linarith [mass_compl x total S]
  let rest : System := (A.erase (S,2)).erase (Sᶜ,1)
  have hrest : rest.card = 4 := by
    have hmem : (Sᶜ,1) ∈ A.erase (S,2) := by simp [low]
    simp [rest,Finset.card_erase_of_mem hmem,Finset.card_erase_of_mem high,acard]
  have hcand := PubLean03Count.candidates_count L lc
  have hbound : ∀ r ∈ rest, (PubLean03Count.bads L r.1 r.2).card ≤ 2 := by
    intro r hr
    have hn1 := (Finset.mem_erase.mp hr).1
    have hn2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hA := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
    apply row_bad_count x hx total L lc hl r (tight r hA) (useful r hA)
    rintro ⟨hc,hb⟩
    have hhigh : (r.1,2) ∈ A := by simpa [← hb] using hA
    have hlow := high_forces_low x hx total A tight useful bad r.1 hc hhigh
    have heq := indPair S r.1 high low hhigh hlow
    exact hn2 (Prod.ext heq.symm hb)
  have hcover : PubLean03Count.candidates L ⊆ rest.biUnion (fun r => PubLean03Count.bads L r.1 r.2) := by
    intro T ht
    have htcard : T.card = 3 := (Finset.mem_filter.mp ht).2.1
    have hpair := PubLean03Count.candidate_pair_good L T ht
    have hfail : ∃ r ∈ A, ¬ RowGood T r := by
      by_contra! h
      exact bad ⟨T,htcard,h⟩
    obtain ⟨r,hr,hfail⟩ := hfail
    have hneHigh : r ≠ (S,2) := by
      intro er; subst r
      apply hfail
      simpa [RowGood,L] using hpair.2
    have hneLow : r ≠ (Sᶜ,1) := by
      intro er; subst r
      apply hfail
      simpa [RowGood,L] using hpair.1
    have hmem : r ∈ rest := by simp [rest,hr,hneHigh,hneLow]
    refine Finset.mem_biUnion.mpr ⟨r,hmem,?_⟩
    exact Finset.mem_filter.mpr ⟨ht,by simpa [RowGood] using hfail⟩
  have h₁ := Finset.card_le_card hcover
  have h₂ := Finset.card_biUnion_le_card_mul rest (fun r => PubLean03Count.bads L r.1 r.2) 2 hbound
  rw [hcand] at h₁
  rw [hrest] at h₂
  omega

/-- Central parity obstruction, conditional only on the explicit prohibition
of two distinct complementary high/low pairs (a consequence of row rank). -/
theorem central_even_rows (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (A : System) (acard : A.card = 6) (tight : Tight x A) (useful : ∀ r ∈ A, Useful r)
    (indPair : TwoPairsForbidden A) (bad : NoTriplet A) :
    ∀ r ∈ A, (r.1.card = 2 ∧ r.2 = 1) ∨ (r.1.card = 4 ∧ r.2 = 2) := by
  have nh := exclude_high x hx total A acard tight useful indPair bad
  have nhigh : ∀ r ∈ A, ¬ (r.1.card = 3 ∧ r.2 = 2) := by
    intro r hr ⟨hc,hb⟩
    exact nh r.1 hc (by simpa [← hb] using hr)
  have nlow : ∀ L : E, L.card = 3 → (L,1) ∉ A := by
    intro L lc hl
    have hm : mass x L = 1 := by simpa [Tight] using tight (L,1) hl
    apply bad
    refine ⟨L,lc,?_⟩
    intro r hr
    exact row_good_at_low x hx total L lc hm r (tight r hr) (useful r hr) (nhigh r hr)
  intro r hr
  rcases useful r hr with ⟨h1,hc|hc⟩|⟨h2,hc|hc⟩
  · exact Or.inl ⟨hc,h1⟩
  · exact False.elim (nlow r.1 hc (by simpa [← h1] using hr))
  · exact False.elim (nhigh r hr ⟨hc,h2⟩)
  · exact Or.inr ⟨hc,h2⟩

/-- The uniform rational residual is forced if the active equations have a
unique solution, as they do under full column rank. -/
theorem central_uniformity (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (A : System) (acard : A.card = 6) (tight : Tight x A) (useful : ∀ r ∈ A, Useful r)
    (indPair : TwoPairsForbidden A) (unique : UniqueSolution A x) (bad : NoTriplet A) :
    x = fun _ => (1/2 : ℚ) := by
  symm
  apply unique
  intro r hr
  rcases central_even_rows x hx total A acard tight useful indPair bad r hr with ⟨hc,hb⟩|⟨hc,hb⟩ <;>
    simp [mass,hc,hb]; norm_num
/-- The row vector of the original binary covering matrix; it is derived from
exactly the same support used in RowGood and Tight. -/
def rowVec (r : Row) : V → ℚ := fun i => if i ∈ r.1 then 1 else 0

def FullRowRank (A : System) : Prop := LinearIndependent ℚ (fun r : A => rowVec r.val)

lemma rank_forbids_two_pairs (A : System) (rank : FullRowRank A) : TwoPairsForbidden A := by
  intro S U hs hsc hu huc
  by_contra hne
  let a : A := ⟨(S,2),hs⟩
  let b : A := ⟨(Sᶜ,1),hsc⟩
  let c : A := ⟨(U,2),hu⟩
  let d : A := ⟨(Uᶜ,1),huc⟩
  have ab : a ≠ b := by simp [a,b]
  have ac : a ≠ c := by simp [a,c,hne]
  have ad : a ≠ d := by simp [a,d]
  have bc : b ≠ c := by simp [b,c]
  have bd : b ≠ d := by simpa [b,d] using hne
  have cd : c ≠ d := by simp [c,d]
  let s : Finset A := {a,b,c,d}
  let g : A → ℚ := fun i => if i = a ∨ i = b then 1 else -1
  have rel : ∑ r ∈ s, g r • rowVec r.val = 0 := by
    have ha : a ∉ ({b,c,d} : Finset A) := by simp [ab,ac,ad]
    have hb : b ∉ ({c,d} : Finset A) := by simp [bc,bd]
    have hc : c ∉ ({d} : Finset A) := by simp [cd]
    rw [show s = {a,b,c,d} from rfl, Finset.sum_insert ha, Finset.sum_insert hb,
      Finset.sum_insert hc, Finset.sum_singleton]
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,g]
    simp [ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd,a,b,c,d,rowVec]
    by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;> simp [hS,hU]
  have hz := (linearIndependent_iff'.mp rank) s g rel a (by simp [s])
  simp [g] at hz

lemma rank_unique_solution (A : System) (acard : A.card = 6) (rank : FullRowRank A)
    (x : V → ℚ) (tight : Tight x A) : UniqueSolution A x := by
  intro y hy
  let l : (V → ℚ) →ₗ[ℚ] ℚ := ∑ i : V, (y i-x i) • (LinearMap.proj i : (V→ℚ) →ₗ[ℚ] ℚ)
  have l_apply (v : V → ℚ) : l v = ∑ i, (y i-x i)*v i := by
    simp [l,LinearMap.sum_apply,smul_eq_mul]
  have l_row (r : Row) : l (rowVec r) = mass y r.1 - mass x r.1 := by
    rw [l_apply]
    simp only [rowVec,mul_ite,mul_one,mul_zero,←Finset.sum_filter]
    simp [mass,Finset.sum_sub_distrib]
  have hs : Submodule.span ℚ (Set.range (fun r : A => rowVec r.val)) = ⊤ := by
    apply LinearIndependent.span_eq_top_of_card_eq_finrank' rank
    simp [acard,Module.finrank_fintype_fun_eq_card]
  have hsub : Submodule.span ℚ (Set.range (fun r : A => rowVec r.val)) ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro v ⟨r,rfl⟩
    change rowVec r.val ∈ LinearMap.ker l
    rw [LinearMap.mem_ker,l_row,tight r.val r.property,hy r.val r.property,sub_self]
  rw [hs] at hsub
  ext i
  have hm : (Pi.single i (1 : ℚ) : V → ℚ) ∈ LinearMap.ker l := hsub (by simp)
  rw [LinearMap.mem_ker,l_apply] at hm
  simpa [Pi.single_apply,mul_ite,eq_comm] using sub_eq_zero.mp (show y i - x i = 0 by simpa [Pi.single_apply,mul_ite,eq_comm] using hm)

/-- Central uniformity from six useful, tight, linearly independent rows. -/
theorem central_uniformity_full_rank (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (A : System) (acard : A.card = 6) (tight : Tight x A) (useful : ∀ r ∈ A, Useful r)
    (rank : FullRowRank A) (bad : NoTriplet A) : x = fun _ => (1/2 : ℚ) :=
  central_uniformity x hx total A acard tight useful (rank_forbids_two_pairs A rank)
    (rank_unique_solution A acard rank x tight) bad

/-- The four useful row types follow from tightness and the ability of the
row to reject some triplet. This connects the local proof to the general
binary covering model without manually prescribing a catalogue of rows. -/
lemma useful_of_tight_triplet_rejected (x : V → ℚ) (hx : Strict x)
    (total : mass x univ = 3) (r : Row) (tight : mass x r.1 = (r.2 : ℚ))
    (rejected : ∃ T : E, T.card = 3 ∧ ¬ RowGood T r) : Useful r := by
  obtain ⟨T,ht,hbad⟩ := rejected
  have hbad' : ¬ r.2 ≤ (T ∩ r.1).card := hbad
  have hbpos : 0 < r.2 := by omega
  have hn : r.1.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hz : mass x r.1 = 0 := by simp [he,mass]
    have hbzero : (r.2 : ℚ) = 0 := by linarith
    exact (by omega : r.2 ≠ 0) (by exact_mod_cast hbzero)
  have hlt := mass_lt_card x hx _ hn
  have hbcard : r.2 < r.1.card := by
    rw [tight] at hlt
    exact_mod_cast hlt
  have hmassle := mass_mono x hx (Finset.subset_univ r.1)
  have hle : r.2 ≤ 3 := by
    rw [tight,total] at hmassle
    exact_mod_cast hmassle
  have hne3 : r.2 ≠ 3 := by
    intro eq
    have he : r.1 = univ := mass_injective_subset x hx (Finset.subset_univ _) (by simp [tight,eq,total])
    apply hbad'
    rw [he,Finset.inter_univ,ht,eq]
  have hUnion : (T ∪ r.1).card ≤ 6 := by simpa using Finset.card_le_univ (s:=T ∪ r.1)
  have hcard := Finset.card_union_add_card_inter T r.1
  unfold Useful
  omega

/-- The parity statement itself, with genuine linear independence. -/
theorem central_obstruction_all_even_full_rank (x : V → ℚ) (hx : Strict x)
    (total : mass x univ = 3) (A : System) (acard : A.card = 6)
    (tight : Tight x A) (useful : ∀ r ∈ A, Useful r) (rank : FullRowRank A) (bad : NoTriplet A) :
    ∀ r ∈ A, (r.1.card = 2 ∧ r.2 = 1) ∨ (r.1.card = 4 ∧ r.2 = 2) :=
  central_even_rows x hx total A acard tight useful (rank_forbids_two_pairs A rank) bad

/-- Generic version: six tight independent rows, each individually capable of
rejecting a triplet, with no admissible triplet. No catalogue hypothesis. -/
theorem central_obstruction_uniform (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (A : System) (acard : A.card = 6) (tight : Tight x A)
    (eachRejects : ∀ r ∈ A, ∃ T : E, T.card = 3 ∧ ¬ RowGood T r)
    (rank : FullRowRank A) (bad : NoTriplet A) : x = fun _ => (1/2 : ℚ) := by
  apply central_uniformity_full_rank x hx total A acard tight _ rank bad
  intro r hr
  exact useful_of_tight_triplet_rejected x hx total r (tight r hr) (eachRejects r hr)

/-- The red/blue graph is constructed from one source of truth: the rows. -/
def blueEdges (A : System) : Finset E := (A.filter (fun r => r.2 = 1)).image Prod.fst
def redEdges (A : System) : Finset E := (A.filter (fun r => r.2 = 2)).image (fun r => r.1ᶜ)
def graphGood (B R : Finset E) (T : E) : Prop :=
  (∀ e ∈ B, ¬ e ⊆ Tᶜ) ∧ (∀ e ∈ R, ¬ e ⊆ T)

theorem graph_bridge (A : System)
    (even : ∀ r ∈ A, (r.1.card = 2 ∧ r.2 = 1) ∨ (r.1.card = 4 ∧ r.2 = 2))
    (T : E) (ht : T.card = 3) : Admissible A T ↔ graphGood (blueEdges A) (redEdges A) T := by
  constructor
  · intro h
    constructor
    · intro e he
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hA,hb⟩ := Finset.mem_filter.mp hr
      rcases even r hA with ⟨hc,_⟩|⟨_,hb'⟩
      · apply (PubLean03Count.blue_row_equiv T _ ht hc).mp
        simpa [RowGood,hb] using h r hA
      · omega
    · intro e he
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hA,hb⟩ := Finset.mem_filter.mp hr
      rcases even r hA with ⟨_,hb'⟩|⟨hc,_⟩
      · omega
      · apply (PubLean03Count.red_row_equiv T _ ht hc).mp
        simpa [RowGood,hb] using h r hA
  · intro h r hr
    rcases even r hr with ⟨hc,hb⟩|⟨hc,hb⟩
    · have he : r.1 ∈ blueEdges A := Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,hb⟩,rfl⟩
      simpa [RowGood,hb] using (PubLean03Count.blue_row_equiv T _ ht hc).mpr (h.1 _ he)
    · have he : r.1ᶜ ∈ redEdges A := Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,hb⟩,rfl⟩
      simpa [RowGood,hb] using (PubLean03Count.red_row_equiv T _ ht hc).mpr (h.2 _ he)

theorem graph_edge_cards (A : System)
    (even : ∀ r ∈ A, (r.1.card = 2 ∧ r.2 = 1) ∨ (r.1.card = 4 ∧ r.2 = 2)) :
    (∀ e ∈ blueEdges A, e.card = 2) ∧ (∀ e ∈ redEdges A, e.card = 2) := by
  constructor
  · intro e he
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hA,hb⟩ := Finset.mem_filter.mp hr
    rcases even r hA with ⟨hc,_⟩|⟨_,hb'⟩
    · exact hc
    · omega
  · intro e he
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hA,hb⟩ := Finset.mem_filter.mp hr
    rcases even r hA with ⟨_,hb'⟩|⟨hc,_⟩
    · omega
    · simp [Finset.card_compl,hc]

theorem graph_count (A : System)
    (even : ∀ r ∈ A, (r.1.card = 2 ∧ r.2 = 1) ∨ (r.1.card = 4 ∧ r.2 = 2)) :
    (blueEdges A).card + (redEdges A).card = A.card := by
  have hb : (blueEdges A).card = (A.filter (fun r => r.2 = 1)).card := by
    unfold blueEdges
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    refine Prod.ext he ?_
    exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  have hr : (redEdges A).card = (A.filter (fun r => r.2 = 2)).card := by
    unfold redEdges
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    refine Prod.ext (compl_injective he) ?_
    exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  have hdis : Disjoint (A.filter (fun r => r.2 = 1)) (A.filter (fun r => r.2 = 2)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    have hh := (Finset.mem_filter.mp h1).2
    have hh' := (Finset.mem_filter.mp h2).2
    omega
  have hu : A.filter (fun r => r.2 = 1) ∪ A.filter (fun r => r.2 = 2) = A := by
    ext r
    simp only [Finset.mem_union,Finset.mem_filter]
    constructor
    · tauto
    · intro hr
      rcases even r hr with ⟨_,h⟩|⟨_,h⟩
      · exact Or.inl ⟨hr,h⟩
      · exact Or.inr ⟨hr,h⟩
  rw [hb,hr,←Finset.card_union_of_disjoint hdis,hu]
/-- Complete generic reduction of the six-variable, total-three residual
obstruction to a uniform point and an obstructive six-edge graph. The later
classification of the five graph types is deliberately a separate theorem. -/
theorem central_graph_reduction (x : V → ℚ) (hx : Strict x) (total : mass x univ = 3)
    (A : System) (acard : A.card = 6) (tight : Tight x A)
    (eachRejects : ∀ r ∈ A, ∃ T : E, T.card = 3 ∧ ¬ RowGood T r)
    (rank : FullRowRank A) (bad : NoTriplet A) :
    x = (fun _ => (1/2 : ℚ)) ∧
    (blueEdges A).card + (redEdges A).card = 6 ∧
    (∀ e ∈ blueEdges A, e.card = 2) ∧ (∀ e ∈ redEdges A, e.card = 2) ∧
    ¬ ∃ T : E, T.card = 3 ∧ graphGood (blueEdges A) (redEdges A) T := by
  have useful : ∀ r ∈ A, Useful r := fun r hr => useful_of_tight_triplet_rejected x hx total r (tight r hr) (eachRejects r hr)
  have heven := central_obstruction_all_even_full_rank x hx total A acard tight useful rank bad
  have hcards := graph_edge_cards A heven
  refine ⟨central_obstruction_uniform x hx total A acard tight eachRejects rank bad,
    (graph_count A heven).trans acard,hcards.1,hcards.2,?_⟩
  rintro ⟨T,ht,hg⟩
  exact bad ⟨T,ht,(graph_bridge A heven T ht).mpr hg⟩

end PubLean03

/- Axiomatic dependency audit. -/
#print axioms PubLean03.mass_mono
#print axioms PubLean03.mass_compl
#print axioms PubLean03.mass_lt_card
#print axioms PubLean03.mass_inter_small
#print axioms PubLean03.mass_union_inter
#print axioms PubLean03.mass_injective_subset
#print axioms PubLean03.high_forces_low
#print axioms PubLean03.low_intersect_two
#print axioms PubLean03.mass_one_pair_crosses
#print axioms PubLean03.row_bad_count
#print axioms PubLean03.row_good_at_low
#print axioms PubLean03.exclude_high
#print axioms PubLean03.central_even_rows
#print axioms PubLean03.central_uniformity
#print axioms PubLean03.rank_forbids_two_pairs
#print axioms PubLean03.rank_unique_solution
#print axioms PubLean03.central_uniformity_full_rank
#print axioms PubLean03.useful_of_tight_triplet_rejected
#print axioms PubLean03.central_obstruction_all_even_full_rank
#print axioms PubLean03.central_obstruction_uniform
#print axioms PubLean03.graph_bridge
#print axioms PubLean03.graph_edge_cards
#print axioms PubLean03.graph_count
#print axioms PubLean03.central_graph_reduction
#check PubLean03.central_obstruction_uniform
#check PubLean03.central_graph_reduction
