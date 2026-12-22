import PubLean05PackBridge
import PubLean05Residual

namespace PubLean05
open Finset
open scoped BigOperators

/-- All reduced obstructions have integral mass. On such an obstruction
    there is a feasible selection of one additional coordinate. -/
theorem residual_obstruction_rounding {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ)
    (x:Fin n→ℚ) (h:ℕ) (hm:m≤6) (hn:n≤m)
    (hx:Strict x) (hlo:mass x univ≤h) (hle:h≤n) (feas:CoverFeasible A b x)
    (rank:CoverKernel A) (tight: n=6→∀ r,mass x (A r)=b r)
    (bad:¬∃ T:Finset (Fin n),T.card=h ∧ CoverGood A b T) :
    m=6 ∧ mass x univ=h ∧ ∃ T:Finset (Fin n),T.card=h+1 ∧ CoverGood A b T := by
  obtain ⟨h2,h2n⟩ := obstruction_interior A b x h hx hlo hle feas bad
  have hc : h=2 ∨ h=n-2 ∨ (n=6 ∧ h=3) := by omega
  rcases hc with h0|h1|⟨hn6,hh3⟩
  · subst h
    obtain ⟨hm6,ht,_,_⟩ := peripheral_forward_mass A b x hm hx hlo (by omega) feas bad
    obtain ⟨_,_,T,hT,hg⟩ := forward_obstruction_weights A b x hm (hn.trans hm) (by omega) hx ht feas rank bad
    exact ⟨hm6,ht,⟨T,hT,hg⟩⟩
  · subst h
    obtain ⟨hm6,ht,_,_⟩ := peripheral_backward_mass A b x hm hx (by omega) hlo feas bad
    obtain ⟨_,_,T,hT,hg⟩ := backward_obstruction_weights A b x hm (hn.trans hm) (by omega) hx ht feas rank bad
    have hcast : ((n-2:ℕ):ℚ)=(n:ℚ)-2 := by rw [Nat.cast_sub (show 2≤n by omega)]; norm_num
    exact ⟨hm6,ht.trans hcast.symm,⟨T,by omega,hg⟩⟩
  · subst n h
    have hm6:m=6 := by omega
    subst m
    have ht : mass x univ=3 := by
      by_cases he:mass x univ=3
      · exact he
      · have hlt : mass x univ<3 := lt_of_le_of_ne hlo he
        exact False.elim (bad (central_noninteger_indexed A b x hm hx hlt feas))
    obtain ⟨heven,_,_⟩ := central_even_and_orbit A b x hx ht (tight rfl) rank bad
    obtain ⟨T,hT,hg⟩ := even_system_four (indexedRows A b) (indexed_card A b) heven
    exact ⟨rfl,ht,⟨T,hT,(indexed_good A b T).mp hg⟩⟩

/-- At most six binary covering constraints: every feasible rational point
admits a binary solution of cost at most its real-valued rational cost + 1.
No optimal vertex, attainment or independently assumed rank is required. -/
theorem rounding_six {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (hm:m≤6) (box:Box x) (feas:CoverFeasible A b x) :
    ∃ T:Finset (Fin n),CoverGood A b T ∧ (T.card:ℚ)≤mass x univ+1 := by
  classical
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
  have hrank : CoverKernel (resA A y) := fun v hv=>residual_kernel A b y red v (fun r _=>hv r)
  have htight : (fractional y).card=6 → ∀ r,mass z (resA A y r)=resB A b y r := by
    intro h6 r
    obtain ⟨_,ha⟩ := all_active_of_six A b y red hm h6
    have hr : r∈active A b y := by rw [ha];simp
    have he := (mem_filter.mp hr).2
    rw [residual_mass_partition y hy] at he
    change mass z (resA A y r)+((A r∩ones y).card:ℚ)=(b r:ℚ) at he
    simp [resB]
    linarith
  have hround : ∃ S:Finset (Fin ((fractional y).card)),CoverGood (resA A y) (resB A b y) S ∧ (S.card:ℚ)≤mass z univ+1 := by
    by_cases good : ∃ S:Finset (Fin ((fractional y).card)),S.card=h ∧ CoverGood (resA A y) (resB A b y) S
    · obtain ⟨S,hS,hg⟩ := good
      refine ⟨S,hg,?_⟩
      rw [hS]
      exact (Nat.ceil_lt_add_one (mass_nonneg z (fun i=>(hz i).1.le) univ)).le
    · obtain ⟨_,he,S,hS,hg⟩ := residual_obstruction_rounding (resA A y) (resB A b y) z h hm (hf.trans hac)
        hz hlo hle hzf hrank htight good
      refine ⟨S,hg,?_⟩
      rw [hS,he,Nat.cast_add,Nat.cast_one]
  obtain ⟨S,hS,hb⟩ := hround
  refine ⟨liftSet y S,lift_good A b y S hS,?_⟩
  rw [lift_card,Nat.cast_add]
  have hpart := residual_cost y hy
  change mass y univ=mass z univ+(ones y).card at hpart
  linarith

/-- If the fractional cost is not an integer, six rows also admit the
ceil rounding. Integral points at a different fixed-coordinate pattern
are permitted, exactly as in the global value theorem. -/
theorem rounding_six_noninteger {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (hm:m≤6) (box:Box x) (feas:CoverFeasible A b x) (hnon:mass x univ<(⌈mass x univ⌉₊:ℚ)) :
    ∃ T:Finset (Fin n),CoverGood A b T ∧ T.card≤⌈mass x univ⌉₊ := by
  obtain ⟨T,hg,hc⟩ := rounding_six A b x hm box feas
  refine ⟨T,hg,?_⟩
  have hlt : (T.card:ℚ)<((⌈mass x univ⌉₊:ℕ):ℚ)+1 := by linarith
  have hn : T.card<⌈mass x univ⌉₊+1 := by exact_mod_cast hlt
  omega

end PubLean05
