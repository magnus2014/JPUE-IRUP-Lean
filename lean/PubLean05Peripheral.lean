import PubLean05Cover

namespace PubLean05
open Finset
open scoped BigOperators

def forwardU {m n:ℕ} (A:Fin m→Finset (Fin n)) (i:Fin n) :=
  univ.filter (fun r=>i∉A r)
def backwardU {m n:ℕ} (A:Fin m→Finset (Fin n)) (i:Fin n) :=
  univ.filter (fun r=>i∈A r)
def forwardD {m:ℕ} (b:Fin m→ℤ) (r:Fin m) : ℕ := (2-b r).toNat
def backwardD {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (r:Fin m) : ℕ :=
  ((A r).card-(b r):ℤ).toNat

lemma row_forward {m n:ℕ} (A:Fin m→Finset (Fin n)) (r:Fin m) :
    packRow (forwardU A) r=(A r)ᶜ := by ext i; simp [packRow,forwardU]
lemma row_backward {m n:ℕ} (A:Fin m→Finset (Fin n)) (r:Fin m) :
    packRow (backwardU A) r=A r := by ext i; simp [packRow,backwardU]

lemma load_forward {m n:ℕ} (A:Fin m→Finset (Fin n)) (z:Fin n→ℚ)
    (total:mass z univ=2) (r:Fin m) :
    load (forwardU A) z r=2-mass z (A r) := by
  unfold load
  rw [row_forward,mass_compl,total]
lemma load_backward {m n:ℕ} (A:Fin m→Finset (Fin n)) (z:Fin n→ℚ) (r:Fin m) :
    load (backwardU A) (fun i=>1-z i) r=((A r).card:ℚ)-mass z (A r) := by
  unfold load
  rw [row_backward]
  unfold mass
  simp [Finset.sum_sub_distrib]

lemma pair_inter_count {n:ℕ} (S:Finset (Fin n)) {i j:Fin n} (hne:i≠j) :
    (({i,j}∩S).card:ℤ)=(if i∈S then 1 else 0)+(if j∈S then 1 else 0) := by
  have he : ({i,j}∩S)=({i,j}:Finset (Fin n)).filter (fun k=>k∈S) := by ext k; simp
  rw [he]
  by_cases hi:i∈S <;> by_cases hj:j∈S <;> simp [Finset.filter_insert,Finset.filter_singleton,hi,hj,hne]

lemma forward_cap_exact {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (z:Fin n→ℚ)
    (pos:∀ i,0≤z i) (total:mass z univ=2) (feas:CoverFeasible A b z) (r:Fin m) :
    (forwardD b r:ℤ)=2-b r := by
  have hh := mass_mono z pos (subset_univ (A r))
  rw [total] at hh
  have hb : b r≤2 := by exact_mod_cast (feas r).trans hh
  exact Int.toNat_of_nonneg (by omega)
lemma backward_cap_exact {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (z:Fin n→ℚ)
    (small:∀ i,z i≤1) (feas:CoverFeasible A b z) (r:Fin m) :
    (backwardD A b r:ℤ)=((A r).card:ℤ)-b r := by
  have hb : b r≤((A r).card:ℤ) := by exact_mod_cast ((feas r).trans (mass_le_card z small (A r)))
  exact Int.toNat_of_nonneg (by omega)

theorem forward_packing {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (z:Fin n→ℚ)
    (mle:m≤6) (hz:Strict z) (total:mass z univ=2) (feas:CoverFeasible A b z)
    (bad:¬∃ T:Finset (Fin n),T.card=2 ∧ CoverGood A b T) :
    m=6 ∧ (∀ r,b r=1) ∧ (∀ r,mass z (A r)=b r) ∧
    (∀ i,(forwardU A i).card=3) ∧ (∀ i j,i≠j → (forwardU A i∩forwardU A j).Nonempty) := by
  have hcap := forward_cap_exact A b z (fun i=>(hz i).1.le) total feas
  have hfeas (r:Fin m) : load (forwardU A) z r≤forwardD b r := by
    rw [load_forward A z total]
    have hc : (forwardD b r:ℚ)=2-(b r:ℚ) := by exact_mod_cast hcap r
    rw [hc]
    linarith [feas r]
  have hreject (i j:Fin n) (hne:i≠j) :
      ∃ r, forwardD b r < (if r∈forwardU A i then 1 else 0)+(if r∈forwardU A j then 1 else 0) := by
    have hg : ¬ CoverGood A b {i,j} := fun h=>bad ⟨{i,j},card_pair hne,h⟩
    unfold CoverGood at hg
    push_neg at hg
    obtain ⟨r,hr⟩ := hg
    rw [pair_inter_count (A r) hne] at hr
    refine ⟨r,?_⟩
    have hc := hcap r
    by_cases hi:i∈A r <;> by_cases hj:j∈A r <;> simp [forwardU,hi,hj] at hr ⊢ <;> omega
  obtain ⟨hm,hd,hload,hcard,hmeet⟩ := packing_equality _ _ z mle (fun i=>(hz i).1)
    (fun i=>(hz i).2) total hfeas hreject
  have hb (r:Fin m) : b r=1 := by have hc := hcap r; rw [hd r] at hc; omega
  have ht (r:Fin m) : mass z (A r)=b r := by
    have hl := hload r
    rw [load_forward A z total] at hl
    simp [hb]
    linarith
  exact ⟨hm,hb,ht,hcard,hmeet⟩

lemma compl_pair_inter_count {n:ℕ} (S:Finset (Fin n)) {i j:Fin n} (hne:i≠j) :
    (({i,j}ᶜ∩S).card:ℤ) = (S.card:ℤ)-((({i,j}:Finset (Fin n))∩S).card:ℤ) := by
  have he : ({i,j}ᶜ∩S)=S\{i,j} := by ext k; simp [and_comm,and_assoc]
  rw [he]
  have h := Finset.card_sdiff_add_card_inter S ({i,j}:Finset (Fin n))
  rw [inter_comm S] at h
  omega

theorem backward_packing {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (z:Fin n→ℚ)
    (mle:m≤6) (hz:Strict z) (n2:2≤n) (total:mass z univ=(n:ℚ)-2) (feas:CoverFeasible A b z)
    (bad:¬∃ T:Finset (Fin n),T.card=n-2 ∧ CoverGood A b T) :
    m=6 ∧ (∀ r,b r=((A r).card:ℤ)-1) ∧ (∀ r,mass z (A r)=b r) ∧
    (∀ i,(backwardU A i).card=3) ∧ (∀ i j,i≠j → (backwardU A i∩backwardU A j).Nonempty) := by
  let w : Fin n→ℚ := fun i=>1-z i
  have hw : mass w univ=2 := by unfold mass w; rw [Finset.sum_sub_distrib]; simp [mass] at total ⊢; linarith
  have hcap := backward_cap_exact A b z (fun i=>(hz i).2.le) feas
  have hfeas (r:Fin m) : load (backwardU A) w r≤backwardD A b r := by
    change load (backwardU A) (fun i=>1-z i) r≤_
    rw [load_backward]
    have hc : (backwardD A b r:ℚ)=((A r).card:ℚ)-(b r:ℚ) := by exact_mod_cast hcap r
    rw [hc]
    linarith [feas r]
  have hreject (i j:Fin n) (hne:i≠j) :
      ∃ r, backwardD A b r < (if r∈backwardU A i then 1 else 0)+(if r∈backwardU A j then 1 else 0) := by
    have hcard : ({i,j}ᶜ:Finset (Fin n)).card=n-2 := by rw [card_compl,card_pair hne]; simp
    have hg : ¬ CoverGood A b {i,j}ᶜ := fun h=>bad ⟨_,hcard,h⟩
    unfold CoverGood at hg
    push_neg at hg
    obtain ⟨r,hr⟩ := hg
    rw [compl_pair_inter_count (A r) hne,pair_inter_count (A r) hne] at hr
    refine ⟨r,?_⟩
    have hc := hcap r
    by_cases hi:i∈A r <;> by_cases hj:j∈A r <;> simp [backwardU,hi,hj] at hr ⊢ <;> omega
  obtain ⟨hm,hd,hload,hcard,hmeet⟩ := packing_equality _ _ w mle
    (fun i=>sub_pos.mpr (hz i).2) (fun i=>by dsimp [w]; linarith [(hz i).1]) hw hfeas hreject
  have hb (r:Fin m) : b r=((A r).card:ℤ)-1 := by have hc := hcap r; rw [hd r] at hc; omega
  have ht (r:Fin m) : mass z (A r)=b r := by
    have hl := hload r
    change load (backwardU A) (fun i=>1-z i) r=1 at hl
    rw [load_backward] at hl
    have hbr : (b r:ℚ)=((A r).card:ℚ)-1 := by exact_mod_cast hb r
    linarith
  exact ⟨hm,hb,ht,hcard,hmeet⟩

theorem peripheral_forward_mass {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (mle:m≤6) (hx:Strict x) (hlo:mass x univ≤2) (hhi:2<n) (feas:CoverFeasible A b x)
    (bad:¬∃ T:Finset (Fin n),T.card=2 ∧ CoverGood A b T) :
    m=6 ∧ mass x univ=2 ∧ (∀ r,b r=1) ∧ (∀ r,mass x (A r)=b r) := by
  let z := interpolate x 2
  have hzs := interpolated_strict x 2 hx hlo hhi
  have hzsum := interpolated_mass x 2 hlo hhi
  have hzfeas := interpolated_feasible A b x 2 hx hlo hhi feas
  obtain ⟨hm,hb,ht,_,_⟩ := forward_packing A b z mle hzs hzsum hzfeas bad
  let r : Fin m := ⟨0,by omega⟩
  have hne : (A r).Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    have h := ht r
    rw [he,hb] at h
    simp [mass] at h
  have halpha := saturation_forces_mass A b x 2 hx hlo hhi feas r hne (ht r)
  have heq : z=x := by funext i; simp [z,interpolate,theta,halpha]
  refine ⟨hm,halpha,hb,?_⟩
  rw [←heq]; exact ht

theorem peripheral_backward_mass {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (mle:m≤6) (hx:Strict x) (n2:2≤n) (hlo:mass x univ≤(n-2:ℕ)) (feas:CoverFeasible A b x)
    (bad:¬∃ T:Finset (Fin n),T.card=n-2 ∧ CoverGood A b T) :
    m=6 ∧ mass x univ=(n:ℚ)-2 ∧ (∀ r,b r=((A r).card:ℤ)-1) ∧ (∀ r,mass x (A r)=b r) := by
  let h := n-2
  have hhi : h<n := by dsimp [h]; omega
  have hcast : (h:ℚ)=(n:ℚ)-2 := by dsimp [h]; rw [Nat.cast_sub n2]; norm_num
  let z := interpolate x h
  have hzs := interpolated_strict x h hx hlo hhi
  have hzsum := interpolated_mass x h hlo hhi
  rw [hcast] at hzsum
  have hzfeas := interpolated_feasible A b x h hx hlo hhi feas
  obtain ⟨hm,hb,ht,_,_⟩ := backward_packing A b z mle hzs n2 hzsum hzfeas bad
  let r : Fin m := ⟨0,by omega⟩
  have hne : (A r).Nonempty := by
    by_cases hn : (A r).Nonempty
    · exact hn
    · have he := not_nonempty_iff_eq_empty.mp hn
      have hh := ht r
      rw [hb,he] at hh
      simp [mass] at hh
  have halpha := saturation_forces_mass A b x h hx hlo hhi feas r hne (ht r)
  have heq : z=x := by funext i; simp [z,interpolate,theta,halpha]
  refine ⟨hm,halpha.trans hcast,hb,?_⟩
  rw [←heq]; exact ht
end PubLean05
