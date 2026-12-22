import PubLean05Real
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace PubLean05
noncomputable section
open Finset
open scoped BigOperators

def realFractional {n:ℕ} (x:Fin n→ℝ) : Finset (Fin n) := univ.filter (fun i=>0<x i ∧ x i<1)
def realActive {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ) : Finset (Fin m) :=
  univ.filter (fun r=>realMass x (A r)=b r)
def RealDirection {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℝ) : Prop :=
  (∀ i,i∉realFractional x→v i=0) ∧ (∀ r,r∈realActive A b x→ realMass v (A r)=0)
def RealReduced {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ) : Prop :=
  ∀ v,RealDirection A b x v → v=0
def realMove {n:ℕ} (x v:Fin n→ℝ) (t:ℝ) : Fin n→ℝ := fun i=>x i+t*v i
def realCoordEvent {n:ℕ} (x v:Fin n→ℝ) (i:Fin n) : ℝ :=
  if 0<v i then (1-x i)/v i else x i/(-v i)
def realRowEvent {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℝ) (r:Fin m) : ℝ :=
  (realMass x (A r)-(b r:ℝ))/(-realMass v (A r))
def realEvents {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℝ) : Finset ℝ :=
  ((univ.filter (fun i=>v i≠0)).image (realCoordEvent x v)) ∪
  ((univ.filter (fun r=>realMass v (A r)<0)).image (realRowEvent A b x v))

lemma realMass_move {n:ℕ} (x v:Fin n→ℝ) (t:ℝ) (S:Finset (Fin n)) :
    realMass (realMove x v t) S=realMass x S+t*realMass v S := by
  unfold realMass realMove
  rw [Finset.sum_add_distrib,Finset.mul_sum]

lemma realDirection_neg {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℝ)
    (hv:RealDirection A b x v) : RealDirection A b x (-v) := by
  refine ⟨?_,?_⟩
  · intro i hi; simp [hv.1 i hi]
  · intro r hr
    change (∑ i∈A r,-v i)=0
    rw [Finset.sum_neg_distrib]
    change -realMass v (A r)=0
    simp [hv.2 r hr]

lemma realNonzero_coord {n:ℕ} (v:Fin n→ℝ) (hne:v≠0) : ∃ i,v i≠0 := by
  by_contra! h
  exact hne (funext h)

lemma realEvents_nonempty {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℝ)
    (hne:v≠0) : (realEvents A b x v).Nonempty := by
  obtain ⟨i,hi⟩ := realNonzero_coord v hne
  refine ⟨realCoordEvent x v i,mem_union_left _ (mem_image_of_mem _ ?_)⟩
  simp [hi]

lemma realEvents_positive {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℝ)
    (feas:RealFeasible A b x) (hv:RealDirection A b x v) (s:ℝ) (hs:s∈realEvents A b x v) :
    0<s := by
  rcases mem_union.mp hs with hc|hr
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    have hvi := (mem_filter.mp hi).2
    have hfi : i∈realFractional x := by
      by_contra hh; exact hvi (hv.1 i hh)
    have hxi := (mem_filter.mp hfi).2
    unfold realCoordEvent
    split_ifs with hp
    · exact div_pos (sub_pos.mpr hxi.2) hp
    · exact div_pos hxi.1 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hvi))
  · obtain ⟨r,hrf,rfl⟩ := mem_image.mp hr
    have hvr := (mem_filter.mp hrf).2
    have hra : r∉realActive A b x := by
      intro hh; rw [hv.2 r hh] at hvr; exact (lt_irrefl _ hvr)
    have hslack : (b r:ℝ)<realMass x (A r) := by
      apply lt_of_le_of_ne (feas r)
      intro he; exact hra (mem_filter.mpr ⟨mem_univ _,he.symm⟩)
    exact div_pos (sub_pos.mpr hslack) (neg_pos.mpr hvr)

lemma realMove_box {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℝ)
    (box:RealBox x) (t:ℝ) (ht:0≤t)
    (hmin:∀ s∈realEvents A b x v,t≤s) : RealBox (realMove x v t) := by
  intro i
  by_cases hp : 0<v i
  · have hb := hmin (realCoordEvent x v i)
      (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ne_of_gt hp⟩)))
    unfold realCoordEvent at hb
    rw [if_pos hp] at hb
    have hbound := (le_div_iff₀ hp).mp hb
    have hnon := mul_nonneg ht hp.le
    unfold realMove
    constructor <;> linarith [(box i).1]
  · by_cases hz:v i=0
    · simpa [realMove,hz] using box i
    · have hneg : v i<0 := lt_of_le_of_ne (le_of_not_gt hp) hz
      have hb := hmin (realCoordEvent x v i)
        (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hz⟩)))
      unfold realCoordEvent at hb
      rw [if_neg hp] at hb
      have hbound := (le_div_iff₀ (neg_pos.mpr hneg)).mp hb
      have hnon := mul_nonpos_of_nonneg_of_nonpos ht hneg.le
      unfold realMove
      constructor <;> linarith [(box i).2]

lemma realMove_feasible {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℝ)
    (feas:RealFeasible A b x) (t:ℝ) (ht:0≤t)
    (hmin:∀ s∈realEvents A b x v,t≤s) : RealFeasible A b (realMove x v t) := by
  intro r
  rw [realMass_move]
  by_cases hv:0≤realMass v (A r)
  · linarith [feas r,mul_nonneg ht hv]
  · have hn := lt_of_not_ge hv
    have hb := hmin (realRowEvent A b x v r)
      (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hn⟩)))
    unfold realRowEvent at hb
    have hbound := (le_div_iff₀ (neg_pos.mpr hn)).mp hb
    linarith

def RealVertex {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ) : Prop :=
  RealBox x ∧ RealFeasible A b x ∧
  ∀ u v:Fin n→ℝ, RealBox u → RealBox v → RealFeasible A b u → RealFeasible A b v →
    (∀ i,x i=(u i+v i)/2) → u=v

theorem realVertex_reduced {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ)
    (vert:RealVertex A b x) : RealReduced A b x := by
  classical
  intro v hv
  by_contra hn
  let P := realEvents A b x v
  let Q := realEvents A b x (-v)
  have hp : P.Nonempty := realEvents_nonempty A b x v hn
  have hn' : -v≠0 := by simpa using hn
  have hq : Q.Nonempty := realEvents_nonempty A b x (-v) hn'
  let t:=min (P.min' hp) (Q.min' hq)
  have hp0 : 0<P.min' hp := realEvents_positive A b x v vert.2.1 hv _ (min'_mem _ _)
  have hv' := realDirection_neg A b x v hv
  have hq0 : 0<Q.min' hq := realEvents_positive A b x (-v) vert.2.1 hv' _ (min'_mem _ _)
  have ht : 0<t := lt_min hp0 hq0
  have hminP (s:ℝ) (hs:s∈realEvents A b x v):t≤s :=
    (min_le_left _ _).trans (min'_le P s hs)
  have hminQ (s:ℝ) (hs:s∈realEvents A b x (-v)):t≤s :=
    (min_le_right _ _).trans (min'_le Q s hs)
  let u:=realMove x v t
  let w:=realMove x (-v) t
  have he : u=w := vert.2.2 u w
    (realMove_box A b x v vert.1 t ht.le hminP)
    (realMove_box A b x (-v) vert.1 t ht.le hminQ)
    (realMove_feasible A b x v vert.2.1 t ht.le hminP)
    (realMove_feasible A b x (-v) vert.2.1 t ht.le hminQ)
    (fun i=>by simp [u,w,realMove];ring)
  apply hn
  funext i
  have hh := congrFun he i
  have hh' : 2*t*v i=0 := by change x i+t*v i=x i+t*(-v i) at hh;linarith
  rcases mul_eq_zero.mp hh' with h|h
  · have := mul_pos (show (0:ℝ)<2 by norm_num) ht
    linarith
  · exact h


end
end PubLean05
