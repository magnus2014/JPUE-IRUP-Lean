import PubLean05Packing

namespace PubLean05
open Finset
open scoped BigOperators

def CoverFeasible {m n : ℕ} (A : Fin m→Finset (Fin n)) (b : Fin m→ℤ) (x : Fin n→ℚ) :=
  ∀ r,(b r:ℚ)≤mass x (A r)
def CoverGood {m n : ℕ} (A : Fin m→Finset (Fin n)) (b : Fin m→ℤ) (T : Finset (Fin n)) :=
  ∀ r,b r≤((T∩A r).card:ℤ)
def Strict {n : ℕ} (x : Fin n→ℚ) := ∀ i,0<x i ∧ x i<1
def Box {n : ℕ} (x : Fin n→ℚ) := ∀ i,0≤x i ∧ x i≤1

lemma mass_le_card {n : ℕ} (x : Fin n→ℚ) (hx : ∀ i,x i≤1) (S : Finset (Fin n)) :
    mass x S≤(S.card:ℚ) := by
  have h : (∑ i∈S,x i)≤∑ _i∈S,(1:ℚ) := sum_le_sum (fun i _=>hx i)
  simpa [mass] using h

lemma mass_lt_card {n : ℕ} (x : Fin n→ℚ) (hx : ∀ i,x i<1) (S : Finset (Fin n)) (hne:S.Nonempty) :
    mass x S<(S.card:ℚ) := by
  obtain ⟨i,hi⟩ := hne
  have h : (∑ i∈S,x i)<∑ _i∈S,(1:ℚ) := sum_lt_sum (fun i _=>(hx i).le) ⟨i,hi,hx i⟩
  simpa [mass] using h

lemma mass_compl {n:ℕ} (x:Fin n→ℚ) (S:Finset (Fin n)) :
    mass x Sᶜ = mass x univ - mass x S := by
  unfold mass
  linarith [Finset.sum_compl_add_sum S x]

lemma full_good {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (box:Box x) (feas:CoverFeasible A b x) : CoverGood A b univ := by
  intro r
  have h := (feas r).trans (mass_le_card x (fun i=>(box i).2) (A r))
  simpa using (show b r≤((A r).card:ℤ) by exact_mod_cast h)

def theta {n:ℕ} (x:Fin n→ℚ) (h:ℕ) : ℚ := ((h:ℚ)-mass x univ)/((n:ℚ)-mass x univ)
def interpolate {n:ℕ} (x:Fin n→ℚ) (h:ℕ) : Fin n→ℚ :=
  fun i=>x i+theta x h*(1-x i)

lemma theta_bounds {n:ℕ} (x:Fin n→ℚ) (h:ℕ) (hlo:mass x univ≤h) (hhi:h<n) :
    0≤theta x h ∧ theta x h<1 := by
  have hn : (h:ℚ)<n := by exact_mod_cast hhi
  have hd : 0<(n:ℚ)-mass x univ := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlo) hd.le
  · unfold theta
    apply (div_lt_iff₀ hd).mpr
    linarith

lemma interpolated_mass {n:ℕ} (x:Fin n→ℚ) (h:ℕ) (hlo:mass x univ≤h) (hhi:h<n) :
    mass (interpolate x h) univ=h := by
  have hn : (h:ℚ)<n := by exact_mod_cast hhi
  have hd : 0<(n:ℚ)-mass x univ := by linarith
  have hm : theta x h*((n:ℚ)-mass x univ) = (h:ℚ)-mass x univ := by
    unfold theta
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  unfold mass interpolate
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  change mass x univ+theta x h*((n:ℚ)-mass x univ)=h
  linarith

lemma interpolated_strict {n:ℕ} (x:Fin n→ℚ) (h:ℕ) (hx:Strict x)
    (hlo:mass x univ≤h) (hhi:h<n) : Strict (interpolate x h) := by
  intro i
  have ht := theta_bounds x h hlo hhi
  have hp : 0<1-x i := by linarith [(hx i).2]
  have hnon := mul_nonneg ht.1 hp.le
  have hlt := mul_lt_mul_of_pos_right ht.2 hp
  unfold interpolate
  constructor <;> linarith [(hx i).1]

lemma interpolated_monotone {n:ℕ} (x:Fin n→ℚ) (h:ℕ) (hx:Strict x)
    (hlo:mass x univ≤h) (hhi:h<n) (i:Fin n) : x i≤ interpolate x h i := by
  have ht := (theta_bounds x h hlo hhi).1
  unfold interpolate
  have hm := mul_nonneg ht (sub_nonneg.mpr (hx i).2.le)
  linarith

lemma interpolated_increases {n:ℕ} (x:Fin n→ℚ) (h:ℕ) (hx:Strict x)
    (hlo:mass x univ<h) (hhi:h<n) (i:Fin n) : x i< interpolate x h i := by
  have hn : (h:ℚ)<n := by exact_mod_cast hhi
  have ht : 0<theta x h := div_pos (sub_pos.mpr hlo) (by linarith)
  unfold interpolate
  have hp := mul_pos ht (sub_pos.mpr (hx i).2)
  linarith

lemma interpolated_feasible {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ) (h:ℕ)
    (hx:Strict x) (hlo:mass x univ≤h) (hhi:h<n) (feas:CoverFeasible A b x) :
    CoverFeasible A b (interpolate x h) := fun r => (feas r).trans
      (sum_le_sum (fun i _=>interpolated_monotone x h hx hlo hhi i))

lemma strict_row_after_interpolation {n:ℕ} (x:Fin n→ℚ) (h:ℕ) (hx:Strict x)
    (hlo:mass x univ<h) (hhi:h<n) (S:Finset (Fin n)) (hne:S.Nonempty) :
    mass x S<mass (interpolate x h) S := by
  obtain ⟨i,hi⟩ := hne
  exact sum_lt_sum (fun j _=>(interpolated_increases x h hx hlo hhi j).le)
    ⟨i,hi,interpolated_increases x h hx hlo hhi i⟩

lemma saturation_forces_mass {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ) (h:ℕ)
    (hx:Strict x) (hlo:mass x univ≤h) (hhi:h<n) (feas:CoverFeasible A b x)
    (r:Fin m) (hne:(A r).Nonempty) (tight:mass (interpolate x h) (A r)=b r) :
    mass x univ=h := by
  by_contra hn
  have hlt := lt_of_le_of_ne hlo hn
  have hi := strict_row_after_interpolation x h hx hlt hhi (A r) hne
  linarith [feas r]

lemma good_mono {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ)
    {T U : Finset (Fin n)} (hs:T⊆U) (hg:CoverGood A b T) : CoverGood A b U := by
  intro r
  have hsub : T∩A r⊆U∩A r := by
    intro i hi
    exact mem_inter.mpr ⟨hs (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
  exact (hg r).trans (by exact_mod_cast Finset.card_le_card hsub)

lemma complete_to_card {n:ℕ} (T:Finset (Fin n)) (h:ℕ) (hle:T.card≤h) (hn:h≤n) :
    ∃ U:Finset (Fin n),T⊆U ∧ U.card=h := by
  have hc : h-T.card≤Tᶜ.card := by simp [card_compl]; omega
  obtain ⟨S,hs,hcard⟩ := Finset.exists_subset_card_eq hc
  refine ⟨T∪S,subset_union_left,?_⟩
  have hd : Disjoint T S := Finset.disjoint_left.mpr
    (fun i hi hj=> (mem_compl.mp (hs hj)) hi)
  rw [card_union_of_disjoint hd,hcard]
  omega

lemma good_at_one {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (z:Fin n→ℚ)
    (pos:∀ i,0<z i) (total:mass z univ=1) (feas:CoverFeasible A b z) (i:Fin n) :
    CoverGood A b {i} := by
  intro r
  by_cases hb:b r≤0
  · exact hb.trans (by positivity)
  · have hb1 : 1≤b r := by omega
    have hz : mass z (A r)≤1 := by
      have hh := mass_mono z (fun j=>(pos j).le) (subset_univ (A r))
      simpa [total] using hh
    have hb2 : b r≤1 := by exact_mod_cast ((feas r).trans hz)
    have hbe : b r=1 := by omega
    have hA : A r=univ := by
      by_contra hne
      have hs : A r⊂univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hne⟩
      obtain ⟨j,hj⟩ := Finset.exists_of_ssubset hs
      have hlt : mass z (A r)<mass z univ :=
        Finset.sum_lt_sum_of_subset (subset_univ _) hj.1 hj.2 (pos j) (fun k _ _=>(pos k).le)
      linarith [feas r,show (b r:ℚ)=1 by exact_mod_cast hbe]
    simp [hA,hbe]

lemma good_at_penultimate {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (hx:Strict x) (feas:CoverFeasible A b x) (i:Fin n) :
    CoverGood A b ({i}ᶜ) := by
  intro r
  by_cases hem : A r=∅
  · have hh := feas r
    simp [hem,mass] at hh
    simp [hem]; exact_mod_cast hh
  · have hlt := mass_lt_card x (fun j=>(hx j).2) (A r) (nonempty_iff_ne_empty.mpr hem)
    have hb : b r<((A r).card:ℤ) := by exact_mod_cast lt_of_le_of_lt (feas r) hlt
    have he : ({i}ᶜ∩A r)=(A r).erase i := by ext j; simp [and_comm]
    rw [he]
    have hc : (A r).card≤((A r).erase i).card+1 := by
      by_cases hi:i∈A r
      · rw [card_erase_of_mem hi]; have := card_pos.mpr (show (A r).Nonempty from ⟨i,hi⟩); omega
      · rw [erase_eq_of_not_mem hi]; omega
    omega
end PubLean05
