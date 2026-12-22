import Mathlib.Tactic
import Mathlib.Data.Finset.Card

namespace PubLean05
open Finset
open scoped BigOperators

def mass {n : ℕ} (x : Fin n → ℚ) (S : Finset (Fin n)) : ℚ := ∑ i∈S,x i
def packRow {m n : ℕ} (U : Fin n → Finset (Fin m)) (r : Fin m) :=
  univ.filter (fun i=>r∈U i)
def load {m n : ℕ} (U : Fin n → Finset (Fin m)) (x : Fin n→ℚ) (r : Fin m) := mass x (packRow U r)
def unitRows {m : ℕ} (d : Fin m→ℕ) : Finset (Fin m) := univ.filter (fun r=>d r=1)
def unitSupport {m n : ℕ} (U : Fin n→Finset (Fin m)) (d : Fin m→ℕ) (i : Fin n) :=
  U i ∩ unitRows d

lemma mass_nonneg {n : ℕ} (x : Fin n→ℚ) (hx : ∀ i,0≤x i) (S : Finset (Fin n)) :
    0≤mass x S := Finset.sum_nonneg (fun i _=>hx i)
lemma mass_mono {n : ℕ} (x : Fin n→ℚ) (hx : ∀ i,0≤x i) {S T:Finset (Fin n)} (h:S⊆T) :
    mass x S≤mass x T := Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _=>hx i)
lemma load_sum {m n : ℕ} (U : Fin n→Finset (Fin m)) (x : Fin n→ℚ) (S : Finset (Fin m)) :
    (∑ r∈S, load U x r)=∑ i, ((S∩U i).card:ℚ)*x i := by
  classical
  unfold load mass packRow
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_filter]
  have he : S.filter (fun r=>r∈U i)=S∩U i := by ext r; simp
  rw [he,Finset.sum_const,nsmul_eq_mul]

lemma positive_column_on_row {m n : ℕ} (U : Fin n→Finset (Fin m)) (x : Fin n→ℚ)
    (pos : ∀ i,0<x i) {r : Fin m} {i : Fin n} (hr:r∈U i) :
    0<load U x r := by
  have hsub : {i}⊆packRow U r := singleton_subset_iff.mpr (by simp [packRow,hr])
  have h := mass_mono x (fun j=>(pos j).le) hsub
  change mass x {i}≤load U x r at h
  simp [mass] at h
  exact lt_of_lt_of_le (pos i) h

/-- Pair rejection can only take place on a capacity-one row, because
    positive column weights forbid a nonempty support on capacity zero. -/
lemma rejection_unit_intersection {m n : ℕ} (U : Fin n→Finset (Fin m)) (d : Fin m→ℕ)
    (x : Fin n→ℚ) (pos : ∀ i,0<x i) (feasible : ∀ r,load U x r≤d r)
    {i j : Fin n} (bad : ∃ r, d r < (if r∈U i then 1 else 0)+(if r∈U j then 1 else 0)) :
    (unitSupport U d i ∩ unitSupport U d j).Nonempty := by
  obtain ⟨r,hr⟩ := bad
  have hpos_i (h:r∈U i) : 0<d r := by
    have hl := lt_of_lt_of_le (positive_column_on_row U x pos h) (feasible r)
    exact_mod_cast hl
  have hpos_j (h:r∈U j) : 0<d r := by
    have hl := lt_of_lt_of_le (positive_column_on_row U x pos h) (feasible r)
    exact_mod_cast hl
  by_cases hi:r∈U i <;> by_cases hj:r∈U j
  · have hp := hpos_i hi
    simp [hi,hj] at hr
    have hd : d r=1 := by omega
    exact ⟨r,by simp [unitSupport,unitRows,hi,hj,hd]⟩
  · have hp := hpos_i hi
    simp [hi,hj] at hr
    omega
  · have hp := hpos_j hj
    simp [hi,hj] at hr
    omega
  · simp [hi,hj] at hr

lemma unit_load_bound {m n : ℕ} (U : Fin n→Finset (Fin m)) (d : Fin m→ℕ) (x : Fin n→ℚ)
    (feasible : ∀ r,load U x r≤d r) (S : Finset (Fin m)) (hs:S⊆unitRows d) :
    (∑ r∈S,load U x r)≤S.card := by
  have h : (∑ r∈S,load U x r)≤∑ _r∈S,(1:ℚ) :=
    sum_le_sum (fun r hr=>by have hd : d r=1 := (mem_filter.mp (hs hr)).2; simpa [hd] using feasible r)
  simpa using h

/-- The diagonal contributes |U_i|-1 extra units above the common
    intersection lower bound. Strict positivity forces at least three. -/
lemma unit_support_at_least_three {m n : ℕ} (U : Fin n→Finset (Fin m)) (d : Fin m→ℕ)
    (x : Fin n→ℚ) (pos : ∀ i,0<x i) (small : ∀ i,x i<1)
    (total : mass x univ=2) (feasible : ∀ r,load U x r≤d r)
    (meet : ∀ i j,i≠j → (unitSupport U d i∩unitSupport U d j).Nonempty) (i:Fin n):
    3≤(unitSupport U d i).card := by
  classical
  let S := unitSupport U d i
  have hs : S⊆unitRows d := inter_subset_right
  have hsU : S⊆U i := inter_subset_left
  have hl := unit_load_bound U d x feasible S hs
  rw [load_sum] at hl
  have hdiag : S∩U i=S := inter_eq_left.mpr hsU
  have hnonempty : S.Nonempty := by
    by_contra hn
    have hempty := not_nonempty_iff_eq_empty.mp hn
    have hother : ∃ j:Fin n,j≠i := by
      by_contra! h
      have hall : (univ:Finset (Fin n))={i} := by ext j; simp [h j]
      rw [hall] at total
      simp [mass] at total
      linarith [small i]
    obtain ⟨j,hji⟩ := hother
    have hh := meet i j (Ne.symm hji)
    change (S∩unitSupport U d j).Nonempty at hh
    simp [hempty] at hh
  have hpos : 1≤S.card := card_pos.mpr hnonempty
  have hterm (j:Fin n) : x j + (if j=i then ((S.card:ℚ)-1)*x i else 0) ≤ ((S∩U j).card:ℚ)*x j := by
    by_cases hj:j=i
    · subst j
      rw [hdiag]
      simp
      ring_nf
      rfl
    · have hmeet := meet i j (Ne.symm hj)
      have hsub : S∩unitSupport U d j⊆S∩U j := by intro r hr; exact mem_inter.mpr ⟨(mem_inter.mp hr).1,(mem_inter.mp (mem_inter.mp hr).2).1⟩
      have hcard : 1≤(S∩U j).card := Nat.le_trans (Nat.succ_le_of_lt (card_pos.mpr hmeet)) (card_le_card hsub)
      have hq : (1:ℚ)≤((S∩U j).card:ℚ) := by exact_mod_cast hcard
      simp [hj]
      nlinarith [mul_le_mul_of_nonneg_right hq (pos j).le]
  have hsum : (∑ j, (x j + (if j=i then ((S.card:ℚ)-1)*x i else 0)))≤∑ j, ((S∩U j).card:ℚ)*x j :=
    sum_le_sum (fun j _=>hterm j)
  rw [Finset.sum_add_distrib] at hsum
  change (∑ j:Fin n,x j)=2 at total
  rw [total] at hsum
  simp at hsum
  have hb : 2+((S.card:ℚ)-1)*x i≤(S.card:ℚ) := hsum.trans hl
  change 3≤S.card
  by_cases hn : 3≤S.card
  · exact hn
  · exfalso
    have he : S.card=1 ∨ S.card=2 := by omega
    rcases he with he|he <;> rw [he] at hb <;> norm_num at hb <;> linarith [pos i]

/-- At most six rows, no feasible pair, positive strictly fractional
    weights of mass two: the sharp equality case of the packing lemma. -/
theorem packing_equality {m n : ℕ} (U : Fin n→Finset (Fin m)) (d : Fin m→ℕ)
    (x : Fin n→ℚ) (mle:m≤6)
    (pos : ∀ i,0<x i) (small : ∀ i,x i<1)
    (total : mass x univ=2) (feasible : ∀ r,load U x r≤d r)
    (reject : ∀ i j,i≠j → ∃ r, d r < (if r∈U i then 1 else 0)+(if r∈U j then 1 else 0)) :
    m=6 ∧ (∀ r,d r=1) ∧ (∀ r,load U x r=1) ∧ (∀ i,(U i).card=3) ∧
      (∀ i j,i≠j → (U i∩U j).Nonempty) := by
  classical
  have meet : ∀ i j,i≠j → (unitSupport U d i∩unitSupport U d j).Nonempty :=
    fun i j h=>rejection_unit_intersection U d x pos feasible (reject i j h)
  have hc := unit_support_at_least_three U d x pos small total feasible meet
  let W := unitRows d
  have hl := unit_load_bound U d x feasible W (subset_refl _)
  have hsum := load_sum U x W
  have he (i:Fin n) : W∩U i=unitSupport U d i := inter_comm _ _
  simp_rw [he] at hsum
  have hlow : (∑ i:Fin n, 3*x i)≤∑ i, ((unitSupport U d i).card:ℚ)*x i :=
    sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (by exact_mod_cast hc i) (pos i).le)
  rw [←Finset.mul_sum] at hlow
  change 3*mass x univ≤_ at hlow
  rw [total] at hlow
  have h6 : (6:ℚ)≤(W.card:ℚ) := by linarith
  have hcard : W.card≤m := by simpa using Finset.card_le_univ W
  have hN : 6≤W.card := by exact_mod_cast h6
  have hm : m=6 := by omega
  have hW : W=univ := eq_of_subset_of_card_le (subset_univ _) (by simp; omega)
  have hd (r:Fin m) : d r=1 := by
    have hr : r∈W := by rw [hW]; simp
    exact (mem_filter.mp hr).2
  have hload : ∑ r∈W,load U x r=6 := by
    have hwc : W.card=6 := by rw [hW]; simp [hm]
    rw [hwc] at hl
    apply le_antisymm (by simpa using hl)
    linarith only [hlow,hsum]
  have hrload (r:Fin m) : load U x r=1 := by
    have hle (s:Fin m) : load U x s≤1 := by simpa [hd s] using feasible s
    by_cases hlt : load U x r<1
    · exfalso
      have hh : (∑ s∈W,load U x s)<∑ _s∈W,(1:ℚ) :=
        sum_lt_sum (fun s _=>hle s) ⟨r,by rw [hW];simp,hlt⟩
      rw [hload,hW] at hh
      simp [hm] at hh
    · exact le_antisymm (hle r) (le_of_not_gt hlt)
  have hsupport (i:Fin n) : unitSupport U d i=U i := by unfold unitSupport; change U i∩W=U i; rw [hW,inter_univ]
  have hsize (i:Fin n) : (U i).card=3 := by
    have hge : 3≤(U i).card := by simpa [hsupport] using hc i
    by_cases hgt : 3<(U i).card
    · exfalso
      have hlt : (3:ℚ)<((U i).card:ℚ) := by exact_mod_cast hgt
      have hh : (∑ j:Fin n, 3*x j)<∑ j, ((unitSupport U d j).card:ℚ)*x j :=
        sum_lt_sum (fun j _=>mul_le_mul_of_nonneg_right (by exact_mod_cast hc j) (pos j).le)
          ⟨i,mem_univ _,by rw [hsupport]; exact mul_lt_mul_of_pos_right hlt (pos i)⟩
      rw [←Finset.mul_sum] at hh
      change 3*mass x univ<_ at hh
      rw [total,←hsum,hload] at hh
      norm_num at hh
    · omega
  exact ⟨hm,hd,hrload,hsize,fun i j h=>by simpa [hsupport] using meet i j h⟩
end PubLean05
