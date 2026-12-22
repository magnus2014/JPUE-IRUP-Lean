import PubLean05Residual
import PubLean05Peripheral
import Mathlib.Algebra.Order.Floor.Ring

namespace PubLean05
open Finset
open scoped BigOperators

lemma obstruction_interior {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ) (h:ℕ)
    (hx:Strict x) (hlo:mass x univ≤h) (hle:h≤n) (feas:CoverFeasible A b x)
    (bad:¬∃ T:Finset (Fin n),T.card=h ∧ CoverGood A b T) : 2≤h ∧ h+2≤n := by
  have hn : h<n := by
    by_contra hn
    have he : h=n := by omega
    exact bad ⟨univ,by simp [he], full_good A b x (fun i=>⟨(hx i).1.le,(hx i).2.le⟩) feas⟩
  have hnpos : 0<n := by omega
  let i : Fin n := ⟨0,hnpos⟩
  have hpos : 0<mass x univ := by
    have h := mass_mono x (fun j=>(hx j).1.le) (singleton_subset_iff.mpr (mem_univ i))
    simp [mass] at h
    exact lt_of_lt_of_le (hx i).1 h
  have h0 : h≠0 := by intro he; simp [he] at hlo; linarith
  have h1 : h≠1 := by
    intro he
    have hzs := interpolated_strict x h hx hlo hn
    have hzm := interpolated_mass x h hlo hn
    have hzf := interpolated_feasible A b x h hx hlo hn feas
    have hzm' : mass (interpolate x h) univ=1 := by simpa [he] using hzm
    exact bad ⟨{i},by simp [he],good_at_one A b _ (fun j=>(hzs j).1) hzm' hzf i⟩
  have hlast : h+1≠n := by
    intro he
    exact bad ⟨{i}ᶜ,by rw [card_compl]; simp; omega,good_at_penultimate A b x hx feas i⟩
  omega

theorem residual_rounding_five {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ) (h:ℕ)
    (hm:m≤5) (hn:n≤m) (hx:Strict x) (hlo:mass x univ≤h) (hle:h≤n) (feas:CoverFeasible A b x) :
    ∃ T:Finset (Fin n),T.card=h ∧ CoverGood A b T := by
  classical
  by_contra bad
  obtain ⟨h2,h2n⟩ := obstruction_interior A b x h hx hlo hle feas bad
  have cases : h=2 ∨ h=n-2 := by omega
  rcases cases with he|he
  · subst h
    have hh := (peripheral_forward_mass A b x (by omega) hx hlo (by omega) feas bad).1
    omega
  · subst h
    have hh := (peripheral_backward_mass A b x (by omega) hx (by omega) hlo feas bad).1
    omega

/-- Under at most five binary inequalities, every rational feasible
point can be rounded to an integral solution of cost at most its ceiling.
No optimal vertex or compactness hypothesis is assumed. -/
theorem rounding_five {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (hm:m≤5) (box:Box x) (feas:CoverFeasible A b x) :
    ∃ T:Finset (Fin n),CoverGood A b T ∧ T.card≤⌈mass x univ⌉₊ := by
  obtain ⟨y,hy,hfy,hcost,red⟩ := reduced_exists A b x box feas
  have hf := residual_dimension A b y red
  have hac : (active A b y).card≤m := by simpa using card_le_univ (active A b y)
  let z := resX y
  let h := ⌈mass z univ⌉₊
  have hz := resX_strict y
  have hzf := residual_feasible A b y hy hfy
  have hlo : mass z univ≤h := Nat.le_ceil _
  have hle : h≤(fractional y).card := Nat.ceil_le.mpr (by
    have h := mass_le_card z (fun i=>(hz i).2.le) univ
    simpa using h)
  obtain ⟨S,hS,hgood⟩ := residual_rounding_five (resA A y) (resB A b y) z h hm (hf.trans hac) hz hlo hle hzf
  refine ⟨liftSet y S,lift_good A b y S hgood,?_⟩
  rw [lift_card,hS]
  have hnon := mass_nonneg z (fun i=>(hz i).1.le) univ
  have hpart := residual_cost y hy
  change mass y univ=mass z univ+(ones y).card at hpart
  have hc : h+(ones y).card=⌈mass y univ⌉₊ := by
    rw [hpart,Nat.ceil_add_natCast hnon]
  rw [hc]
  exact Nat.ceil_mono hcost

/-- With five constraints, integer-budget feasibility is exact. -/
theorem integer_budget_five {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (hm:m≤5) (box:Box x) (feas:CoverFeasible A b x) (h:ℕ)
    (hlo:mass x univ≤h) (hle:h≤n) :
    ∃ T:Finset (Fin n),T.card=h ∧ CoverGood A b T := by
  obtain ⟨T,hg,hc⟩ := rounding_five A b x hm box feas
  obtain ⟨U,hsub,hU⟩ := complete_to_card T h (hc.trans (Nat.ceil_le.mpr hlo)) hle
  exact ⟨U,hU,good_mono A b hsub hg⟩
end PubLean05
