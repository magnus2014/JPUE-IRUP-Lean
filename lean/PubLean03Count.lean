import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

namespace PubLean03Count
open Finset
abbrev V := Fin 6
abbrev E := Finset V

def candidates (L:E) : Finset E := univ.filter (fun T => T.card = 3 ∧ (T ∩ L).card = 1)
def bads (L S:E) (b:ℕ) : Finset E := (candidates L).filter (fun T => (T ∩ S).card < b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem candidates_count : ∀ L:E, L.card = 3 → (candidates L).card = 9 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem low_bads : ∀ L S:E, L.card = 3 → S.card = 3 → 2 ≤ (L ∩ S).card → (bads L S 1).card ≤ 1 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem blue_bads : ∀ L S:E, L.card = 3 → S.card = 2 → ¬ S ⊆ L → ¬ S ⊆ Lᶜ → (bads L S 1).card ≤ 2 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem red_bads : ∀ L S:E, L.card = 3 → S.card = 4 → ¬ Sᶜ ⊆ L → ¬ Sᶜ ⊆ Lᶜ → (bads L S 2).card ≤ 2 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem candidate_pair_good : ∀ L T:E, T ∈ candidates L → 1 ≤ (T ∩ L).card ∧ 2 ≤ (T ∩ Lᶜ).card := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem low_good : ∀ L S:E, L.card = 3 → S.card = 3 → 2 ≤ (L ∩ S).card → 1 ≤ (L ∩ S).card := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem blue_good : ∀ L S:E, L.card = 3 → S.card = 2 → ¬ S ⊆ L → ¬ S ⊆ Lᶜ → 1 ≤ (L ∩ S).card := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem red_good : ∀ L S:E, L.card = 3 → S.card = 4 → ¬ Sᶜ ⊆ L → ¬ Sᶜ ⊆ Lᶜ → 2 ≤ (L ∩ S).card := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem blue_row_equiv : ∀ T S:E, T.card = 3 → S.card = 2 → ((1 ≤ (T ∩ S).card) ↔ ¬ S ⊆ Tᶜ) := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem red_row_equiv : ∀ T S:E, T.card = 3 → S.card = 4 → ((2 ≤ (T ∩ S).card) ↔ ¬ Sᶜ ⊆ T) := by decide
end PubLean03Count

/- Axiomatic dependency audit. -/
#print axioms PubLean03Count.candidates_count
#print axioms PubLean03Count.low_bads
#print axioms PubLean03Count.blue_bads
#print axioms PubLean03Count.red_bads
#print axioms PubLean03Count.candidate_pair_good
#print axioms PubLean03Count.low_good
#print axioms PubLean03Count.blue_good
#print axioms PubLean03Count.red_good
#print axioms PubLean03Count.blue_row_equiv
#print axioms PubLean03Count.red_row_equiv
