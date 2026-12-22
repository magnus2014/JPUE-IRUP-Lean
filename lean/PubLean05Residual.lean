import PubLean05Reduce
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.EquivFin

namespace PubLean05
open Finset
open scoped BigOperators

noncomputable def resEquiv {n:ℕ} (x:Fin n→ℚ) : Fin ((fractional x).card) ≃ ↥(fractional x) :=
  (fractional x).equivFin.symm
noncomputable def resEmb {n:ℕ} (x:Fin n→ℚ) : Fin ((fractional x).card) ↪ Fin n :=
  (resEquiv x).toEmbedding.trans (Function.Embedding.subtype _)
noncomputable def resX {n:ℕ} (x:Fin n→ℚ) : Fin ((fractional x).card)→ℚ := fun j=>x (resEmb x j)
noncomputable def resSet {n:ℕ} (x:Fin n→ℚ) (S:Finset (Fin n)) :
    Finset (Fin ((fractional x).card)) := univ.filter (fun j=>resEmb x j∈S)
def ones {n:ℕ} (x:Fin n→ℚ) : Finset (Fin n) := univ.filter (fun i=>x i=1)
noncomputable def resA {m n:ℕ} (A:Fin m→Finset (Fin n)) (x:Fin n→ℚ) :=
  fun r=>resSet x (A r)
def resB {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ) :=
  fun r=>b r-((A r∩ones x).card:ℤ)

lemma resEmb_in_frac {n:ℕ} (x:Fin n→ℚ) (j:Fin ((fractional x).card)) : resEmb x j∈fractional x :=
  (resEquiv x j).property
lemma resEmb_surj_frac {n:ℕ} (x:Fin n→ℚ) {i:Fin n} (hi:i∈fractional x) :
    ∃ j,resEmb x j=i := by
  refine ⟨(resEquiv x).symm ⟨i,hi⟩,?_⟩
  change ((resEquiv x) ((resEquiv x).symm ⟨i,hi⟩)).val=i
  rw [Equiv.apply_symm_apply]
lemma resSet_map {n:ℕ} (x:Fin n→ℚ) (S:Finset (Fin n)) :
    (resSet x S).map (resEmb x)=S∩fractional x := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact mem_inter.mpr ⟨(mem_filter.mp hj).2,resEmb_in_frac x j⟩
  · intro hi
    obtain ⟨j,hj⟩ := resEmb_surj_frac x (mem_inter.mp hi).2
    exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj.symm ▸ (mem_inter.mp hi).1⟩,hj⟩

lemma resX_strict {n:ℕ} (x:Fin n→ℚ) : Strict (resX x) :=
  fun j=>(mem_filter.mp (resEmb_in_frac x j)).2
lemma not_frac_zero_or_one {n:ℕ} (x:Fin n→ℚ) (box:Box x) (i:Fin n) (hi:i∉fractional x) :
    x i=0 ∨ x i=1 := by
  by_cases h0:x i=0
  · exact Or.inl h0
  · right
    by_contra h1
    exact hi (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (box i).1 (Ne.symm h0),lt_of_le_of_ne (box i).2 h1⟩)

lemma ones_not_frac {n:ℕ} (x:Fin n→ℚ) {i:Fin n} (hi:i∈ones x) : i∉fractional x := by
  intro hf
  have he := (mem_filter.mp hi).2
  have hl := (mem_filter.mp hf).2.2
  linarith

lemma residual_mass_partition {n:ℕ} (x:Fin n→ℚ) (box:Box x) (S:Finset (Fin n)) :
    mass x S=mass (resX x) (resSet x S)+((S∩ones x).card:ℚ) := by
  classical
  have hmap : mass (resX x) (resSet x S)=mass x (S∩fractional x) := by
    rw [←resSet_map x S]
    unfold mass resX
    rw [Finset.sum_map]
  have hpart : mass x (S\fractional x)=((S∩ones x).card:ℚ) := by
    unfold mass
    have he (i:Fin n) (hi:i∈S\fractional x) : x i= if x i=1 then 1 else 0 := by
      rcases not_frac_zero_or_one x box i (mem_sdiff.mp hi).2 with h|h <;> simp [h]
    rw [Finset.sum_congr rfl he,←Finset.sum_filter]
    have heq : (S\fractional x).filter (fun i=>x i=1)=S∩ones x := by
      ext i
      constructor
      · intro hi; exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩⟩
      · intro hi
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hi).1,ones_not_frac x (mem_inter.mp hi).2⟩,(mem_filter.mp (mem_inter.mp hi).2).2⟩
    rw [heq]; simp
  rw [hmap,←hpart]
  exact (Finset.sum_sdiff (inter_subset_left : S∩fractional x⊆S)).symm.trans (by
    have heq : S\(S∩fractional x)=S\fractional x := by ext i; simp
    rw [heq]; unfold mass; ring)

lemma residual_cost {n:ℕ} (x:Fin n→ℚ) (box:Box x) :
    mass x univ=mass (resX x) univ+(ones x).card := by
  have h := residual_mass_partition x box univ
  simp [resSet] at h
  exact h

lemma residual_feasible {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (box:Box x) (feas:CoverFeasible A b x) : CoverFeasible (resA A x) (resB A b x) (resX x) := by
  intro r
  have h := feas r
  rw [residual_mass_partition x box (A r)] at h
  simp [resA,resB]
  linarith

noncomputable def extendDirection {n:ℕ} (x:Fin n→ℚ) (v:Fin ((fractional x).card)→ℚ) (i:Fin n) : ℚ :=
  if hi:i∈fractional x then v ((resEquiv x).symm ⟨i,hi⟩) else 0

lemma extendDirection_on {n:ℕ} (x:Fin n→ℚ) (v:Fin ((fractional x).card)→ℚ) (j:Fin ((fractional x).card)) :
    extendDirection x v (resEmb x j)=v j := by
  unfold extendDirection
  rw [dif_pos (resEmb_in_frac x j)]
  congr 1
  change (resEquiv x).symm ⟨(resEquiv x j).val,_⟩=j
  exact (resEquiv x).symm_apply_apply j

lemma extendDirection_mass {n:ℕ} (x:Fin n→ℚ) (v:Fin ((fractional x).card)→ℚ) (S:Finset (Fin n)) :
    mass (extendDirection x v) S=mass v (resSet x S) := by
  have hzero : (∑ i∈S\fractional x,extendDirection x v i)=0 :=
    sum_eq_zero (fun i hi=>dif_neg (mem_sdiff.mp hi).2)
  have heq : S\(S∩fractional x)=S\fractional x := by ext i; simp
  have hs := Finset.sum_sdiff (f:=extendDirection x v) (inter_subset_left : S∩fractional x⊆S)
  rw [heq,hzero,zero_add] at hs
  unfold mass
  rw [←hs,←resSet_map x S,Finset.sum_map]
  exact Finset.sum_congr rfl (fun j _=>extendDirection_on x v j)

lemma residual_kernel {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (red:Reduced A b x) (v:Fin ((fractional x).card)→ℚ)
    (hk:∀ r,r∈active A b x→mass v (resA A x r)=0) : v=0 := by
  have hd : Direction A b x (extendDirection x v) := by
    refine ⟨fun i hi=>dif_neg hi,?_⟩
    intro r hr
    rw [extendDirection_mass]
    exact hk r hr
  have hzero := red _ hd
  funext j
  have h := congrFun hzero (resEmb x j)
  rw [extendDirection_on] at h
  exact h

noncomputable def activeLinear {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ) :
    (Fin ((fractional x).card)→ℚ) →ₗ[ℚ] (↥(active A b x)→ℚ) where
  toFun := fun v r=>mass v (resA A x r.val)
  map_add' := by intro u v; funext r; simp [mass,Finset.sum_add_distrib]
  map_smul' := by intro c v; funext r; simp [mass,Finset.mul_sum]

theorem residual_dimension {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (red:Reduced A b x) : (fractional x).card≤(active A b x).card := by
  let L := activeLinear A b x
  have hi : Function.Injective L := by
    intro u v huv
    have hz : L (u-v)=0 := by rw [map_sub,huv,sub_self]
    have hk (r:Fin m) (hr:r∈active A b x) : mass (u-v) (resA A x r)=0 := by
      exact congrFun hz ⟨r,hr⟩
    exact sub_eq_zero.mp (residual_kernel A b x red (u-v) hk)
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Module.finrank_fintype_fun_eq_card] using h

lemma all_active_of_six {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (red:Reduced A b x) (hm:m≤6) (hf:(fractional x).card=6) :
    m=6 ∧ active A b x=univ := by
  have h := residual_dimension A b x red
  have hc : (active A b x).card≤m := by simpa using card_le_univ (active A b x)
  have hme : m=6 := by omega
  exact ⟨hme,eq_of_subset_of_card_le (subset_univ _) (by simp; omega)⟩

noncomputable def liftSet {n:ℕ} (x:Fin n→ℚ) (T:Finset (Fin ((fractional x).card))) : Finset (Fin n) :=
  T.map (resEmb x)∪ones x

lemma lift_disjoint {n:ℕ} (x:Fin n→ℚ) (T:Finset (Fin ((fractional x).card))) :
    Disjoint (T.map (resEmb x)) (ones x) := by
  apply Finset.disjoint_left.mpr
  intro i hi ho
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact ones_not_frac x ho (resEmb_in_frac x j)

lemma lift_card {n:ℕ} (x:Fin n→ℚ) (T:Finset (Fin ((fractional x).card))) :
    (liftSet x T).card=T.card+(ones x).card := by
  unfold liftSet
  rw [card_union_of_disjoint (lift_disjoint x T),card_map]

lemma lift_inter_count {n:ℕ} (x:Fin n→ℚ) (T:Finset (Fin ((fractional x).card))) (S:Finset (Fin n)) :
    (liftSet x T∩S).card=(T∩resSet x S).card+(ones x∩S).card := by
  have heq : T.map (resEmb x)∩S=(T∩resSet x S).map (resEmb x) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp (mem_inter.mp hi).1
      exact mem_map.mpr ⟨j,mem_inter.mpr ⟨hj,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hi).2⟩⟩,rfl⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact mem_inter.mpr ⟨mem_map.mpr ⟨j,(mem_inter.mp hj).1,rfl⟩,(mem_filter.mp (mem_inter.mp hj).2).2⟩
  have hd : Disjoint (T.map (resEmb x)∩S) (ones x∩S) :=
    (lift_disjoint x T).mono inter_subset_left inter_subset_left
  unfold liftSet
  rw [union_inter_distrib_right,card_union_of_disjoint hd,heq,card_map]

lemma lift_good {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (T:Finset (Fin ((fractional x).card))) (hg:CoverGood (resA A x) (resB A b x) T) :
    CoverGood A b (liftSet x T) := by
  intro r
  rw [lift_inter_count]
  have hh := hg r
  unfold resA resB at hh
  rw [inter_comm (A r)] at hh
  simp only [Nat.cast_add]
  omega

end PubLean05
