import PubLean04BRank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace PubLean04B
open Finset
open scoped BigOperators

def ColKernelZero {n : ℕ} (U : Fin n → Finset R) : Prop :=
  ∀ z : Fin n → ℚ, (∀ r, mass z (row U r)=0) → z=0

def incidence (U : Fin 6 → Finset R) : Matrix R (Fin 6) ℚ :=
  fun r i => if r∈U i then 1 else 0

lemma incidence_mulVec (U : Fin 6 → Finset R) (z : Fin 6 → ℚ) (r:R) :
    (incidence U).mulVec z r = mass z (row U r) := by
  unfold Matrix.mulVec dotProduct incidence mass row
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:r∈U i <;> simp [hi]

/-- On six columns the column kernel and the row kernel are linked by
    injectivity = surjectivity of an endomorphism, without a determinant. -/
theorem row_rank_of_column_rank (U : Fin 6 → Finset R) (rank : ColKernelZero U) :
    RowKernelZero U := by
  let L : (Fin 6 → ℚ) →ₗ[ℚ] (R → ℚ) := Matrix.mulVecLin (incidence U)
  have hL : ∀ z r, L z r = mass z (row U r) := by
    intro z r
    exact incidence_mulVec U z r
  have hinj : Function.Injective L := by
    intro a b hab
    have hzero : L (a-b)=0 := by rw [map_sub,hab,sub_self]
    have hk : ∀ r, mass (a-b) (row U r)=0 := by
      intro r
      rw [← hL,hzero]
      rfl
    exact sub_eq_zero.mp (rank (a-b) hk)
  have hsurj := (LinearMap.injective_iff_surjective (f:=L)).mp hinj
  intro y hy
  funext r
  let e : R → ℚ := fun s=> if s=r then 1 else 0
  obtain ⟨z,hz⟩ := hsurj e
  have h1 : (∑ s : R, y s * L z s) = y r := by
    rw [hz]
    simp [e,mul_ite]
  have h2 : (∑ s : R, y s * L z s) = 0 := by
    simp_rw [hL,mass,row,Finset.sum_filter,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have he (s:R) : y s * (if s∈U i then z i else 0) = if s∈U i then y s*z i else 0 := by
      by_cases h:s∈U i <;> simp [h]
    simp_rw [he]
    rw [←Finset.sum_filter]
    have heq : univ.filter (fun s => s∈U i)=U i := by ext s; simp
    rw [heq, ←Finset.sum_mul,hy,zero_mul]
  rw [h1] at h2
  exact h2

theorem peripheral_six_weights_column_rank (U : Fin 6 → Finset R) (x : Fin 6 → ℚ)
    (card : ∀ i, (U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j, i ≠ j → (U i ∩ U j).Nonempty)
    (pos : ∀ i, 0 < x i) (total : mass x univ=2)
    (rows : ∀ r, mass x (row U r)=1) (rank : ColKernelZero U) :
    (∀ i, (neigh U i).card=1) ∧ x=(fun _=>1/3) :=
  peripheral_six_weights U x card inj meet pos total rows (row_rank_of_column_rank U rank)

end PubLean04B
