import PubLean05Central
import PubLean05IRUP5
import PubLean04Universal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace PubLean05
open Finset
open scoped BigOperators

def indexedRows {m:ℕ} (A:Fin m→E) (b:Fin m→ℤ) : System :=
  univ.image (fun r=>(A r,(b r).toNat))
lemma indexed_card {m:ℕ} (A:Fin m→E) (b:Fin m→ℤ) : (indexedRows A b).card≤m := by
  unfold indexedRows
  exact card_image_le.trans (by simp)

lemma indexed_feasible {m:ℕ} (A:Fin m→E) (b:Fin m→ℤ) (x:V→ℚ)
    (pos:∀ i,0≤x i) (feas:CoverFeasible A b x) :
    ∀ r∈indexedRows A b,(r.2:ℚ)≤mass x r.1 := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  by_cases hb:0≤b i
  · have hc : ((b i).toNat:ℤ)=b i := Int.toNat_of_nonneg hb
    have hcq : ((b i).toNat:ℚ)=(b i:ℚ) := by exact_mod_cast hc
    change ((b i).toNat:ℚ)≤mass x (A i)
    rw [hcq]; exact feas i
  · have hzero : (b i).toNat=0 := Int.toNat_eq_zero.mpr (le_of_not_ge hb)
    change ((b i).toNat:ℚ)≤mass x (A i)
    rw [hzero]; exact mass_nonneg x pos _

lemma indexed_good {m:ℕ} (A:Fin m→E) (b:Fin m→ℤ) (T:E) :
    PubLean03.Admissible (indexedRows A b) T ↔ CoverGood A b T := by
  constructor
  · intro h r
    have hh := h (A r,(b r).toNat) (mem_image_of_mem _ (mem_univ r))
    change (b r).toNat≤(T∩A r).card at hh
    by_cases hn:0≤b r
    · have he := Int.toNat_of_nonneg hn
      have hh' : ((b r).toNat:ℤ)≤((T∩A r).card:ℤ) := by exact_mod_cast hh
      rw [he] at hh'; exact hh'
    · exact (le_of_lt (lt_of_not_ge hn)).trans (by positivity)
  · intro h r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    have hh := h i
    change (b i).toNat≤(T∩A i).card
    omega

lemma no_triplet_indexed {m:ℕ} (A:Fin m→E) (b:Fin m→ℤ)
    (bad:¬∃ T:E,T.card=3 ∧ CoverGood A b T) : PubLean03.NoTriplet (indexedRows A b) :=
  fun h=>by obtain ⟨T,ht,hg⟩ := h; exact bad ⟨T,ht,(indexed_good A b T).mp hg⟩

theorem central_noninteger_indexed {m:ℕ} (A:Fin m→E) (b:Fin m→ℤ) (x:V→ℚ)
    (hm:m≤6) (hx:Strict x) (total:mass x univ<3) (feas:CoverFeasible A b x) :
    ∃ T:E,T.card=3 ∧ CoverGood A b T := by
  obtain ⟨T,ht,hg⟩ := central_noninteger_rounding (indexedRows A b) x hx
    ((indexed_card A b).trans hm) total (indexed_feasible A b x (fun i=>(hx i).1.le) feas)
  exact ⟨T,ht,(indexed_good A b T).mp hg⟩

def CoverKernel {m n:ℕ} (A:Fin m→Finset (Fin n)) : Prop :=
  ∀ v:Fin n→ℚ, (∀ r,mass v (A r)=0)→v=0

def rowMatrix (A:V→E) : Matrix V V ℚ := fun r j=>if j∈A r then 1 else 0
lemma rowMatrix_mulVec (A:V→E) (v:V→ℚ) (r:V) :
    (rowMatrix A).mulVec v r=mass v (A r) := by
  change (∑ j:V,(if j∈A r then (1:ℚ) else 0)*v j)=∑ j∈A r,v j
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [←sum_filter]
  congr 1
  ext j; simp

lemma rows_independent (A:V→E) (rank:CoverKernel A) : LinearIndependent ℚ (rowMatrix A).row := by
  let L : (V→ℚ)→ₗ[ℚ](V→ℚ) := Matrix.mulVecLin (rowMatrix A)
  have he (v:V→ℚ) (r:V) : L v r=mass v (A r) := rowMatrix_mulVec A v r
  have hinj : Function.Injective L := by
    intro u v huv
    have hz : L (u-v)=0 := by rw [map_sub,huv,sub_self]
    have hk (r:V) : mass (u-v) (A r)=0 := by rw [←he,hz]; rfl
    exact sub_eq_zero.mp (rank (u-v) hk)
  have hm : Function.Injective (rowMatrix A).mulVec := hinj
  exact Matrix.linearIndependent_rows_of_isUnit ((Matrix.mulVec_injective_iff_isUnit).mp hm)

lemma indexed_full_rank (A:V→E) (b:V→ℤ) (rank:CoverKernel A) :
    (indexedRows A b).card=6 ∧ PubLean03.FullRowRank (indexedRows A b) := by
  classical
  have hlin := rows_independent A rank
  have hinj : Function.Injective (fun r:V=>(A r,(b r).toNat)) := by
    intro r s he
    have ha := congrArg Prod.fst he
    change A r=A s at ha
    apply hlin.injective
    funext j
    simp [rowMatrix,ha]
  refine ⟨by unfold indexedRows; rw [card_image_of_injective _ hinj];decide,?_⟩
  let f : ↥(indexedRows A b)→V := fun r=>Classical.choose (mem_image.mp r.property)
  have hf (r:↥(indexedRows A b)) : (A (f r),(b (f r)).toNat)=r.val :=
    (Classical.choose_spec (mem_image.mp r.property)).2
  have hfi : Function.Injective f := by
    intro r s he
    apply Subtype.ext
    rw [←hf r,←hf s,he]
  have hl := hlin.comp f hfi
  have hh : (fun r:↥(indexedRows A b)=>PubLean03.rowVec r.val)=(fun r=> (rowMatrix A).row (f r)) := by
    funext r j
    have he := congrArg Prod.fst (hf r)
    change A (f r)=r.val.1 at he
    simp [PubLean03.rowVec,rowMatrix,he]
  unfold PubLean03.FullRowRank
  rw [hh]
  exact hl

lemma indexed_tight (A:V→E) (b:V→ℤ) (x:V→ℚ) (hx:Strict x)
    (tight:∀ r,mass x (A r)=b r) : PubLean03.Tight x (indexedRows A b) := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  have h := mass_nonneg x (fun i=>(hx i).1.le) (A i)
  rw [tight] at h
  have hb : 0≤b i := by exact_mod_cast h
  have hc : ((b i).toNat:ℚ)=(b i:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hb
  change mass x (A i)=((b i).toNat:ℚ)
  rw [hc,tight]

/-- At most five rows, even if specified as an arbitrary finite set,
    admit a triplet when a feasible point of mass at most three exists. -/
lemma five_system_rounding (S:System) (x:V→ℚ) (card:S.card≤5) (box:Box x)
    (feas:∀ r∈S,(r.2:ℚ)≤mass x r.1) (total:mass x univ≤3) :
    ∃ T:E,T.card=3 ∧ PubLean03.Admissible S T := by
  classical
  let p : Fin S.card ≃ ↥S := S.equivFin.symm
  let A : Fin S.card→E := fun i=>(p i).val.1
  let b : Fin S.card→ℤ := fun i=>(p i).val.2
  have hfeas : CoverFeasible A b x := by
    intro r
    exact feas (p r).val (p r).property
  obtain ⟨T,ht,hg⟩ := integer_budget_five A b x card box hfeas 3 total (by decide)
  refine ⟨T,ht,?_⟩
  intro r hr
  have hh := hg (p.symm ⟨r,hr⟩)
  dsimp [A,b] at hh
  rw [Equiv.apply_symm_apply] at hh
  exact_mod_cast hh

lemma central_each_rejects (S:System) (x:V→ℚ) (card:S.card≤6) (box:Box x)
    (feas:∀ r∈S,(r.2:ℚ)≤mass x r.1) (total:mass x univ≤3) (bad:PubLean03.NoTriplet S) :
    ∀ r∈S,Rejects r := by
  intro r hr
  have hc : (S.erase r).card≤5 := by rw [card_erase_of_mem hr];omega
  obtain ⟨T,ht,hg⟩ := five_system_rounding (S.erase r) x hc box
    (fun s hs=>feas s (mem_erase.mp hs).2) total
  refine ⟨T,ht,?_⟩
  intro hgood
  apply bad
  refine ⟨T,ht,?_⟩
  intro s hs
  by_cases he:s=r
  · simpa [he] using hgood
  · exact hg s (mem_erase.mpr ⟨he,hs⟩)

theorem central_even_and_orbit (A:V→E) (b:V→ℤ) (x:V→ℚ)
    (hx:Strict x) (total:mass x univ=3) (tight:∀ r,mass x (A r)=b r)
    (rank:CoverKernel A) (bad:¬∃ T:E,T.card=3 ∧ CoverGood A b T) :
    (∀ r∈indexedRows A b,(r.1.card=2 ∧ r.2=1) ∨ (r.1.card=4 ∧ r.2=2)) ∧
    x=(fun _=>1/2) ∧ ∃ p:Equiv.Perm V,∃ k:Fin 5,
      (PubLean02.colored (PubLean03.blueEdges (indexedRows A b)) (PubLean03.redEdges (indexedRows A b))).image
        (fun a=>(a.1,a.2.map p.toEmbedding))=PubLean02.graphRep k := by
  let S:=indexedRows A b
  have hs := indexed_full_rank A b rank
  have ht := indexed_tight A b x hx tight
  have hbad := no_triplet_indexed A b bad
  have hfeas : ∀ r∈S,(r.2:ℚ)≤mass x r.1 := fun r hr=>(ht r hr).ge
  have hr := central_each_rejects S x hs.1.le (fun i=>⟨(hx i).1.le,(hx i).2.le⟩) hfeas total.le hbad
  have huse (r:Row) (hm:r∈S) := PubLean03.useful_of_tight_triplet_rejected x hx total r (ht r hm) (hr r hm)
  exact ⟨PubLean03.central_obstruction_all_even_full_rank x hx total S hs.1 ht huse hs.2 hbad,
    PubLean03.central_obstruction_classification x hx total S hs.1 ht hr hs.2 hbad⟩

lemma even_system_four (S:System) (card:S.card≤6)
    (even:∀ r∈S,(r.1.card=2 ∧ r.2=1) ∨ (r.1.card=4 ∧ r.2=2)) :
    ∃ T:E,T.card=4 ∧ PubLean03.Admissible S T := by
  classical
  let B:Finset E := PubLean03.blueEdges S
  have hBc : B.card≤6 := card_image_le.trans ((card_filter_le _ _).trans card)
  let P:Finset E := (univ:E).powersetCard 2
  have hP : P.card=15 := by unfold P; rw [card_powersetCard]; decide
  have hne : ¬P⊆B := by intro hh; have :=card_le_card hh; omega
  obtain ⟨e,he,hB⟩ := not_subset.mp hne
  have he2 := (mem_powersetCard.mp he).2
  refine ⟨eᶜ,by rw [card_compl,he2];decide,?_⟩
  intro r hr
  rcases even r hr with h|h
  · change r.2≤(eᶜ∩r.1).card
    by_contra hn
    have hem : eᶜ∩r.1=∅ := card_eq_zero.mp (by omega)
    have hsub : r.1⊆e := by
      intro i hi
      by_contra hi'
      have hh := mem_inter.mpr ⟨mem_compl.mpr hi',hi⟩
      rw [hem] at hh
      exact not_mem_empty _ hh
    have heq : r.1=e := eq_of_subset_of_card_le hsub (by rw [h.1,he2])
    apply hB
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,h.2⟩,heq⟩
  · change r.2≤(eᶜ∩r.1).card
    have hsum : (r.1∩eᶜ).card+(r.1∩e).card=r.1.card := by
      rw [←sdiff_eq_inter_compl,card_sdiff_add_card_inter]
    have hl := card_le_card (inter_subset_right : r.1∩e⊆e)
    rw [inter_comm]
    omega
end PubLean05
