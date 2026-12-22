import PubLean05Optimum
import Mathlib.Data.Real.Archimedean

namespace PubLean05
open Finset
open scoped BigOperators

def realMass {n:ℕ} (x:Fin n→ℝ) (S:Finset (Fin n)) : ℝ := ∑ i∈S,x i
def RealBox {n:ℕ} (x:Fin n→ℝ) := ∀ i,0≤x i ∧ x i≤1
def RealFeasible {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ) :=
  ∀ r,(b r:ℝ)≤realMass x (A r)
def RealOptimal {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ) :=
  RealBox x ∧ RealFeasible A b x ∧ ∀ y,RealBox y→RealFeasible A b y→ realMass x univ≤realMass y univ

lemma cast_mass {n:ℕ} (x:Fin n→ℚ) (S:Finset (Fin n)) :
    (mass x S:ℝ)=realMass (fun i=>(x i:ℝ)) S := by simp [mass,realMass]
lemma cast_box {n:ℕ} (x:Fin n→ℚ) (h:Box x) : RealBox (fun i=>(x i:ℝ)) := by
  intro i; change 0≤(x i:ℝ) ∧ (x i:ℝ)≤1; exact ⟨by exact_mod_cast (h i).1,by exact_mod_cast (h i).2⟩
lemma cast_feasible {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (h:CoverFeasible A b x) : RealFeasible A b (fun i=>(x i:ℝ)) := by
  intro r; rw [←cast_mass]; exact_mod_cast h r

/-- Rational feasible points approximate real feasible points from above,
    using monotonicity of the binary covering inequalities. -/
theorem rational_approximation {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ)
    (box:RealBox x) (feas:RealFeasible A b x) (δ:ℝ) (hδ:0<δ) :
    ∃ q:Fin n→ℚ, Box q ∧ CoverFeasible A b q ∧ (mass q univ:ℝ)<realMass x univ+δ := by
  classical
  let ε:=δ/((n:ℝ)+1)
  have he:0<ε := div_pos hδ (by positivity)
  have hcoord (i:Fin n) : ∃ q:ℚ,x i≤(q:ℝ) ∧ (q:ℝ)≤1 ∧ (q:ℝ)<x i+ε := by
    by_cases h:x i=1
    · exact ⟨1,by simp [h],by norm_num,by simp [h,he]⟩
    · have hlt : x i<1 := lt_of_le_of_ne (box i).2 h
      have hh : x i<min 1 (x i+ε) := lt_min hlt (by linarith)
      obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn hh
      exact ⟨q,hq1.le,(lt_of_lt_of_le hq2 (min_le_left _ _)).le,lt_of_lt_of_le hq2 (min_le_right _ _)⟩
  choose q hq using hcoord
  refine ⟨q,?_,?_,?_⟩
  · intro i
    exact ⟨by exact_mod_cast (box i).1.trans (hq i).1,by exact_mod_cast (hq i).2.1⟩
  · intro r
    have hh : realMass x (A r)≤realMass (fun i=>(q i:ℝ)) (A r) :=
      sum_le_sum (fun i _=>(hq i).1)
    have h := (feas r).trans hh
    rw [←cast_mass] at h
    exact_mod_cast h
  · rw [cast_mass]
    have hsum : (∑ i:Fin n,(q i:ℝ))≤∑ i:Fin n,(x i+ε) :=
      sum_le_sum (fun i _=>(hq i).2.2.le)
    rw [sum_add_distrib] at hsum
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    change realMass (fun i=>(q i:ℝ)) univ≤realMass x univ+(n:ℝ)*ε at hsum
    have hmul : ε*((n:ℝ)+1)=δ := by unfold ε; exact div_mul_cancel₀ _ (by positivity)
    linarith only [hsum,hmul,he]

/-- Every real feasible instance with integer data admits an attained
real optimum at a rational vertex. -/
theorem real_optimum_rational {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ)
    (box:RealBox x) (feas:RealFeasible A b x) :
    ∃ y:Fin n→ℚ,Vertex A b y ∧ RealOptimal A b (fun i=>(y i:ℝ)) := by
  obtain ⟨q,hq,hfq,_⟩ := rational_approximation A b x box feas 1 (by norm_num)
  obtain ⟨y,hv,ho⟩ := rational_optimum_exists A b q hq hfq
  refine ⟨y,hv,⟨cast_box y ho.1,cast_feasible A b y ho.2.1,?_⟩⟩
  intro z hz hfz
  rw [←cast_mass]
  by_contra hn
  have hlt : realMass z univ<(mass y univ:ℝ) := lt_of_not_ge hn
  obtain ⟨p,hp,hfp,hcost⟩ := rational_approximation A b z hz hfz _ (sub_pos.mpr hlt)
  have hh : (mass y univ:ℝ)≤(mass p univ:ℝ) := by exact_mod_cast ho.2.2 p hp hfp
  linarith

lemma ceil_rat_real (x:ℚ) : ⌈(x:ℝ)⌉₊=⌈x⌉₊ := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    exact_mod_cast Nat.le_ceil x
  · apply Nat.ceil_le.mpr
    exact_mod_cast Nat.le_ceil (x:ℝ)

/-- The value theorem with real fractional optimum and integer optimum.
The optimal rational vertex is explicit in the existential conclusion. -/
theorem real_optimal_values {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ)
    (hm:m≤6) (box:RealBox x) (feas:RealFeasible A b x) :
    ∃ y:Fin n→ℚ,∃ T:Finset (Fin n),Vertex A b y ∧ RealOptimal A b (fun i=>(y i:ℝ)) ∧
      CoverGood A b T ∧ (∀ U,CoverGood A b U→T.card≤U.card) ∧
      realMass (fun i=>(y i:ℝ)) univ≤(T.card:ℝ) ∧
      (T.card:ℝ)≤realMass (fun i=>(y i:ℝ)) univ+1 ∧
      (m≤5→T.card=⌈realMass (fun i=>(y i:ℝ)) univ⌉₊) ∧
      (realMass (fun i=>(y i:ℝ)) univ<(⌈realMass (fun i=>(y i:ℝ)) univ⌉₊:ℝ)→
        T.card=⌈realMass (fun i=>(y i:ℝ)) univ⌉₊) := by
  obtain ⟨y,hv,ho⟩ := real_optimum_rational A b x box feas
  obtain ⟨z,T,hzo,hzv,hT,hmin,hlo,hhi,h5,hni⟩ := optimal_values A b y hm hv.1 hv.2.1
  have hcost : mass z univ=mass y univ := by
    have h1 := hzo.2.2 y hv.1 hv.2.1
    have h2 := ho.2.2 (fun i=>(z i:ℝ)) (cast_box z hzo.1) (cast_feasible A b z hzo.2.1)
    rw [←cast_mass,←cast_mass] at h2
    exact le_antisymm h1 (by exact_mod_cast h2)
  refine ⟨y,T,hv,ho,hT,hmin,?_,?_,?_,?_⟩
  · rw [←cast_mass,←hcost];exact_mod_cast hlo
  · rw [←cast_mass,←hcost];exact_mod_cast hhi
  · intro h
    rw [←cast_mass,←hcost,ceil_rat_real]
    exact h5 h
  · rw [←cast_mass,←hcost,ceil_rat_real]
    intro h
    exact hni (by exact_mod_cast h)
end PubLean05
