import Mathlib.Tactic
import Mathlib.Data.Finset.Card

namespace PubLean04B
open Finset
open scoped BigOperators

abbrev R := Fin 6
def mass {n : ℕ} (x : Fin n → ℚ) (S : Finset (Fin n)) : ℚ := ∑ i ∈ S, x i
def neigh {n : ℕ} (U : Fin n → Finset R) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => j ≠ i ∧ (U i ∩ U j).card = 2)
def row {n : ℕ} (U : Fin n → Finset R) (r : R) : Finset (Fin n) :=
  univ.filter (fun i => r ∈ U i)

lemma mass_nonneg {n : ℕ} (x : Fin n → ℚ) (hx : ∀ i, 0 ≤ x i) (S : Finset (Fin n)) : 0 ≤ mass x S :=
  Finset.sum_nonneg (fun i _ => hx i)

lemma mass_mono {n : ℕ} (x : Fin n → ℚ) (hx : ∀ i, 0 ≤ x i)
    {A B : Finset (Fin n)} (h : A ⊆ B) : mass x A ≤ mass x B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hx i)

lemma mass_rows {n : ℕ} (U : Fin n → Finset R) (x : Fin n → ℚ) (S : Finset R) :
    (∑ r ∈ S, mass x (row U r)) = ∑ i, ((S ∩ U i).card : ℚ) * x i := by
  classical
  unfold mass row
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_filter]
  have h : S.filter (fun r => r ∈ U i) = S ∩ U i := by ext r; simp
  rw [h,Finset.sum_const,nsmul_eq_mul]

lemma neigh_symm {n : ℕ} (U : Fin n → Finset R) (i j : Fin n) :
    j ∈ neigh U i ↔ i ∈ neigh U j := by
  simp [neigh,ne_comm,inter_comm]

lemma neigh_self {n : ℕ} (U : Fin n → Finset R) (i : Fin n) : i ∉ neigh U i := by
  simp [neigh]

/-- Triplets of six rows with positive weights adding up to two, all row loads one:
    the exact Gram equation is derived from the incidence data. -/
theorem gram_equation {n : ℕ} (U : Fin n → Finset R) (x : Fin n → ℚ)
    (card : ∀ i, (U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j, i ≠ j → (U i ∩ U j).Nonempty)
    (total : mass x univ = 2) (rows : ∀ r, mass x (row U r) = 1) (i : Fin n) :
    2*x i + mass x (neigh U i) = 1 := by
  classical
  have h := mass_rows U x (U i)
  have hl : (∑ r ∈ U i, mass x (row U r)) = 3 := by simp [rows,card]
  rw [hl] at h
  have hsplit (j : Fin n) :
      ((U i ∩ U j).card : ℚ) * x j = x j + (if j=i then 2*x i else 0) +
        (if j ∈ neigh U i then x j else 0) := by
    by_cases hj : j=i
    · subst j
      simp [card,neigh]
      ring
    · have hpos : 1 ≤ (U i ∩ U j).card := Finset.card_pos.mpr (meet i j (Ne.symm hj))
      have hle : (U i ∩ U j).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans (card i).le
      have hne : (U i ∩ U j).card ≠ 3 := by
        intro he
        have h1 : U i ∩ U j = U i := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [he,card])
        have sub : U i ⊆ U j := by rw [←h1]; exact Finset.inter_subset_right
        exact hj (inj (Finset.eq_of_subset_of_card_le sub (by rw [card,card])).symm)
      have hd : (U i ∩ U j).card = 1 ∨ (U i ∩ U j).card = 2 := by omega
      rcases hd with hd|hd <;> simp [neigh,hj,hd] <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib] at h
  have h1 : (∑ j : Fin n, if j=i then 2*x i else 0) = 2*x i := by simp
  have h2 : (∑ j : Fin n, if j ∈ neigh U i then x j else 0) = mass x (neigh U i) := by
    rw [←Finset.sum_filter]
    congr 1
    ext j; simp
  change (∑ j : Fin n, x j) = 2 at total
  rw [h1,h2,total] at h
  linarith


theorem weight_half {n : ℕ} (U : Fin n → Finset R) (x : Fin n → ℚ)
    (pos : ∀ i, 0 < x i) (gram : ∀ i, 2*x i + mass x (neigh U i)=1) (i : Fin n) :
    x i ≤ 1/2 := by
  have hn := mass_nonneg x (fun j => (pos j).le) (neigh U i)
  linarith [gram i]

/-- Degree bound by deficits, valid before any graph classification. -/
theorem degree_bound {n : ℕ} (U : Fin n → Finset R) (x : Fin n → ℚ)
    (pos : ∀ i, 0 < x i) (total : mass x univ=2)
    (gram : ∀ i, 2*x i + mass x (neigh U i)=1) (i : Fin n) :
    (neigh U i).card + 4 ≤ n := by
  classical
  let t : Fin n → ℚ := fun j => 1/2-x j
  have ht : ∀ j, 0 ≤ t j := fun j => sub_nonneg.mpr (weight_half U x pos gram j)
  have htlt : t i < 1/2 := by dsimp [t]; linarith [pos i]
  have htot : mass t univ = (n:ℚ)/2-2 := by
    unfold mass t at *
    rw [Finset.sum_sub_distrib,total]
    simp [div_eq_mul_inv]
  have hgr : 2*t i + mass t (neigh U i) = ((neigh U i).card:ℚ)/2 := by
    have hg := gram i
    unfold mass t at *
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,nsmul_eq_mul]
    linarith
  have hmem : i ∉ neigh U i := neigh_self U i
  have hsub : insert i (neigh U i) ⊆ univ := subset_univ _
  have hle := mass_mono t ht hsub
  change (∑ j ∈ insert i (neigh U i),t j) ≤ mass t univ at hle
  rw [Finset.sum_insert hmem] at hle
  change t i + mass t (neigh U i) ≤ mass t univ at hle
  have hstrict : ((neigh U i).card:ℚ) < n-3 := by
    rw [htot] at hle
    linarith only [hgr, hle, htlt]
  by_contra hn
  have hnat : n ≤ (neigh U i).card+3 := by omega
  have hr : (n:ℚ) ≤ ((neigh U i).card:ℚ)+3 := by exact_mod_cast hnat
  linarith only [hstrict,hr]


lemma sum_neigh_mass {n : ℕ} (U : Fin n → Finset R) (x : Fin n → ℚ) :
    (∑ i, mass x (neigh U i)) = ∑ i, ((neigh U i).card:ℚ)*x i := by
  classical
  unfold mass neigh
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_filter]
  have h : univ.filter (fun j : Fin n => i ≠ j ∧ (U j ∩ U i).card = 2) =
      univ.filter (fun j : Fin n => j ≠ i ∧ (U i ∩ U j).card = 2) := by
    ext j; simp [ne_comm,inter_comm]
  rw [h,Finset.sum_const,nsmul_eq_mul]

theorem weighted_degree_sum {n : ℕ} (U : Fin n → Finset R) (x : Fin n → ℚ)
    (total : mass x univ=2) (gram : ∀ i, 2*x i + mass x (neigh U i)=1) :
    (∑ i, ((neigh U i).card:ℚ)*x i) = (n:ℚ)-4 := by
  have h : (∑ i : Fin n, (2*x i + mass x (neigh U i))) = ∑ _i : Fin n, (1:ℚ) := Finset.sum_congr rfl (fun i _ => gram i)
  rw [Finset.sum_add_distrib, ←Finset.mul_sum, sum_neigh_mass] at h
  change 2 * mass x univ + _ = _ at h
  rw [total] at h
  simp at h
  linarith

end PubLean04B
