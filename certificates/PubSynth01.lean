import Std

/-! PUB-LEAN-01: finite certificates for the eight residual forms in
PUB-SYNTH-01 REV1. The integer cases use kernel `decide`, not `native_decide`.
The linear lower bounds cover all nonnegative rational points represented
as integer numerators over a positive common denominator q. They are
individual instance certificates, NOT a proof of the universal classification.
No mathlib dependency. -/
namespace PubSynth
set_option linter.unusedVariables false

structure Instance where
  n : Nat
  h : Nat
  numerator : Nat
  denominator : Nat
  rows : List (Nat × Nat)

def weight (n mask : Nat) : Nat :=
  (List.range n).countP (fun i => mask.testBit i)

def rowCount (n mask support : Nat) : Nat :=
  (List.range n).countP (fun i => mask.testBit i && support.testBit i)

def admissible (c : Instance) (mask : Nat) : Bool :=
  c.rows.all (fun r => decide (r.2 ≤ rowCount c.n mask r.1))

def optimumCount (c : Instance) : Nat :=
  (List.range (2^c.n)).countP
    (fun mask => admissible c mask && decide (weight c.n mask = c.h + 1))

def uniformFeasible (c : Instance) : Bool :=
  decide (0 < c.denominator ∧ c.numerator ≤ c.denominator ∧
          c.n * c.numerator = c.h * c.denominator) &&
  c.rows.all (fun r => decide (r.2 * c.denominator ≤
                              weight c.n r.1 * c.numerator))

-- All data use bit i-1 for vertex i, and paired entries (support, rhs).

def P4 : Instance := ⟨4, 2, 1, 2, [(3, 1), (5, 1), (9, 1), (6, 1), (10, 1), (12, 1)]⟩

theorem P4_integer_lower : ∀ mask : Fin (2^4),
    admissible P4 mask.val = true → 3 ≤ weight 4 mask.val := by decide

theorem P4_integer_upper : ∃ mask : Fin (2^4),
    admissible P4 mask.val = true ∧ weight 4 mask.val = 3 := by
  exact ⟨⟨7, by decide⟩, by decide⟩

theorem P4_integer_count : optimumCount P4 = 4 := by decide

theorem P4_uniform_feasible : uniformFeasible P4 = true := by decide

theorem P4_scaled_fractional_lower (x1 x2 x3 x4 q : Nat)
    (r1 : x1 + x2 ≥ 1 * q)
    (r2 : x1 + x3 ≥ 1 * q)
    (r3 : x1 + x4 ≥ 1 * q)
    (r4 : x2 + x3 ≥ 1 * q)
    (r5 : x2 + x4 ≥ 1 * q)
    (r6 : x3 + x4 ≥ 1 * q)
    : x1 + x2 + x3 + x4 ≥ 2 * q := by omega

def P6 : Instance := ⟨6, 2, 1, 3, [(44, 1), (28, 1), (50, 1), (49, 1), (11, 1), (7, 1)]⟩

theorem P6_integer_lower : ∀ mask : Fin (2^6),
    admissible P6 mask.val = true → 3 ≤ weight 6 mask.val := by decide

theorem P6_integer_upper : ∃ mask : Fin (2^6),
    admissible P6 mask.val = true ∧ weight 6 mask.val = 3 := by
  exact ⟨⟨7, by decide⟩, by decide⟩

theorem P6_integer_count : optimumCount P6 = 14 := by decide

theorem P6_uniform_feasible : uniformFeasible P6 = true := by decide

theorem P6_scaled_fractional_lower (x1 x2 x3 x4 x5 x6 q : Nat)
    (r1 : x3 + x4 + x6 ≥ 1 * q)
    (r2 : x3 + x4 + x5 ≥ 1 * q)
    (r3 : x2 + x5 + x6 ≥ 1 * q)
    (r4 : x1 + x5 + x6 ≥ 1 * q)
    (r5 : x1 + x2 + x4 ≥ 1 * q)
    (r6 : x1 + x2 + x3 ≥ 1 * q)
    : x1 + x2 + x3 + x4 + x5 + x6 ≥ 2 * q := by omega

def P6dual : Instance := ⟨6, 4, 2, 3, [(19, 2), (35, 2), (13, 2), (14, 2), (52, 2), (56, 2)]⟩

theorem P6dual_integer_lower : ∀ mask : Fin (2^6),
    admissible P6dual mask.val = true → 5 ≤ weight 6 mask.val := by decide

theorem P6dual_integer_upper : ∃ mask : Fin (2^6),
    admissible P6dual mask.val = true ∧ weight 6 mask.val = 5 := by
  exact ⟨⟨31, by decide⟩, by decide⟩

theorem P6dual_integer_count : optimumCount P6dual = 6 := by decide

theorem P6dual_uniform_feasible : uniformFeasible P6dual = true := by decide

theorem P6dual_scaled_fractional_lower (x1 x2 x3 x4 x5 x6 q : Nat)
    (r1 : x1 + x2 + x5 ≥ 2 * q)
    (r2 : x1 + x2 + x6 ≥ 2 * q)
    (r3 : x1 + x3 + x4 ≥ 2 * q)
    (r4 : x2 + x3 + x4 ≥ 2 * q)
    (r5 : x3 + x5 + x6 ≥ 2 * q)
    (r6 : x4 + x5 + x6 ≥ 2 * q)
    : x1 + x2 + x3 + x4 + x5 + x6 ≥ 4 * q := by omega

def C1 : Instance := ⟨6, 3, 1, 2, [(3, 1), (5, 1), (9, 1), (30, 2), (46, 2), (48, 1)]⟩

theorem C1_integer_lower : ∀ mask : Fin (2^6),
    admissible C1 mask.val = true → 4 ≤ weight 6 mask.val := by decide

theorem C1_integer_upper : ∃ mask : Fin (2^6),
    admissible C1 mask.val = true ∧ weight 6 mask.val = 4 := by
  exact ⟨⟨23, by decide⟩, by decide⟩

theorem C1_integer_count : optimumCount C1 = 11 := by decide

theorem C1_uniform_feasible : uniformFeasible C1 = true := by decide

theorem C1_scaled_fractional_lower (x1 x2 x3 x4 x5 x6 q : Nat)
    (r1 : x1 + x2 ≥ 1 * q)
    (r2 : x1 + x3 ≥ 1 * q)
    (r3 : x1 + x4 ≥ 1 * q)
    (r4 : x2 + x3 + x4 + x5 ≥ 2 * q)
    (r5 : x2 + x3 + x4 + x6 ≥ 2 * q)
    (r6 : x5 + x6 ≥ 1 * q)
    : x1 + x2 + x3 + x4 + x5 + x6 ≥ 3 * q := by omega

def C2 : Instance := ⟨6, 3, 1, 2, [(3, 1), (5, 1), (6, 1), (24, 1), (40, 1), (48, 1)]⟩

theorem C2_integer_lower : ∀ mask : Fin (2^6),
    admissible C2 mask.val = true → 4 ≤ weight 6 mask.val := by decide

theorem C2_integer_upper : ∃ mask : Fin (2^6),
    admissible C2 mask.val = true ∧ weight 6 mask.val = 4 := by
  exact ⟨⟨27, by decide⟩, by decide⟩

theorem C2_integer_count : optimumCount C2 = 9 := by decide

theorem C2_uniform_feasible : uniformFeasible C2 = true := by decide

theorem C2_scaled_fractional_lower (x1 x2 x3 x4 x5 x6 q : Nat)
    (r1 : x1 + x2 ≥ 1 * q)
    (r2 : x1 + x3 ≥ 1 * q)
    (r3 : x2 + x3 ≥ 1 * q)
    (r4 : x4 + x5 ≥ 1 * q)
    (r5 : x4 + x6 ≥ 1 * q)
    (r6 : x5 + x6 ≥ 1 * q)
    : x1 + x2 + x3 + x4 + x5 + x6 ≥ 3 * q := by omega

def C3 : Instance := ⟨6, 3, 1, 2, [(3, 1), (5, 1), (24, 1), (46, 2), (54, 2), (57, 2)]⟩

theorem C3_integer_lower : ∀ mask : Fin (2^6),
    admissible C3 mask.val = true → 4 ≤ weight 6 mask.val := by decide

theorem C3_integer_upper : ∃ mask : Fin (2^6),
    admissible C3 mask.val = true ∧ weight 6 mask.val = 4 := by
  exact ⟨⟨15, by decide⟩, by decide⟩

theorem C3_integer_count : optimumCount C3 = 12 := by decide

theorem C3_uniform_feasible : uniformFeasible C3 = true := by decide

theorem C3_scaled_fractional_lower (x1 x2 x3 x4 x5 x6 q : Nat)
    (r1 : x1 + x2 ≥ 1 * q)
    (r2 : x1 + x3 ≥ 1 * q)
    (r3 : x4 + x5 ≥ 1 * q)
    (r4 : x2 + x3 + x4 + x6 ≥ 2 * q)
    (r5 : x2 + x3 + x5 + x6 ≥ 2 * q)
    (r6 : x1 + x4 + x5 + x6 ≥ 2 * q)
    : x1 + x2 + x3 + x4 + x5 + x6 ≥ 3 * q := by omega

def C4 : Instance := ⟨6, 3, 1, 2, [(3, 1), (5, 1), (30, 2), (46, 2), (54, 2), (57, 2)]⟩

theorem C4_integer_lower : ∀ mask : Fin (2^6),
    admissible C4 mask.val = true → 4 ≤ weight 6 mask.val := by decide

theorem C4_integer_upper : ∃ mask : Fin (2^6),
    admissible C4 mask.val = true ∧ weight 6 mask.val = 4 := by
  exact ⟨⟨15, by decide⟩, by decide⟩

theorem C4_integer_count : optimumCount C4 = 13 := by decide

theorem C4_uniform_feasible : uniformFeasible C4 = true := by decide

theorem C4_scaled_fractional_lower (x1 x2 x3 x4 x5 x6 q : Nat)
    (r1 : x1 + x2 ≥ 1 * q)
    (r2 : x1 + x3 ≥ 1 * q)
    (r3 : x2 + x3 + x4 + x5 ≥ 2 * q)
    (r4 : x2 + x3 + x4 + x6 ≥ 2 * q)
    (r5 : x2 + x3 + x5 + x6 ≥ 2 * q)
    (r6 : x1 + x4 + x5 + x6 ≥ 2 * q)
    : x1 + x2 + x3 + x4 + x5 + x6 ≥ 3 * q := by omega

def C5 : Instance := ⟨6, 3, 1, 2, [(15, 2), (23, 2), (39, 2), (57, 2), (58, 2), (60, 2)]⟩

theorem C5_integer_lower : ∀ mask : Fin (2^6),
    admissible C5 mask.val = true → 4 ≤ weight 6 mask.val := by decide

theorem C5_integer_upper : ∃ mask : Fin (2^6),
    admissible C5 mask.val = true ∧ weight 6 mask.val = 4 := by
  exact ⟨⟨15, by decide⟩, by decide⟩

theorem C5_integer_count : optimumCount C5 = 15 := by decide

theorem C5_uniform_feasible : uniformFeasible C5 = true := by decide

theorem C5_scaled_fractional_lower (x1 x2 x3 x4 x5 x6 q : Nat)
    (r1 : x1 + x2 + x3 + x4 ≥ 2 * q)
    (r2 : x1 + x2 + x3 + x5 ≥ 2 * q)
    (r3 : x1 + x2 + x3 + x6 ≥ 2 * q)
    (r4 : x1 + x4 + x5 + x6 ≥ 2 * q)
    (r5 : x2 + x4 + x5 + x6 ≥ 2 * q)
    (r6 : x3 + x4 + x5 + x6 ≥ 2 * q)
    : x1 + x2 + x3 + x4 + x5 + x6 ≥ 3 * q := by omega

/- Analytic sublemma in §4.2, over integer potentials. Positive common
scaling preserves it for rational potentials. The combinatorial graph
argument using at most nine edges is not formalized by this sublemma.
-/
theorem sorted_potential_separation (d₁ d₂ d₃ d₄ d₅ d₆ : Int)
    (o₁ : d₁ ≥ d₂) (o₂ : d₂ ≥ d₃) (o₃ : d₃ ≥ d₄)
    (o₄ : d₄ ≥ d₅) (o₅ : d₅ ≥ d₆)
    (zero : d₁ + d₂ + d₃ + d₄ + d₅ + d₆ = 0)
    (pos : d₄ + d₅ > 0) :
      d₁+d₂>0 ∧ d₁+d₃>0 ∧ d₁+d₄>0 ∧ d₁+d₅>0 ∧
      d₂+d₃>0 ∧ d₂+d₄>0 ∧ d₂+d₅>0 ∧ d₃+d₄>0 ∧ d₃+d₅>0 ∧ d₄+d₅>0 ∧
      d₁+d₆<0 ∧ d₂+d₆<0 ∧ d₃+d₆<0 ∧ d₄+d₆<0 ∧ d₅+d₆<0 := by
  repeat' constructor <;> omega

/- Six-centre example from §8.1. Masks AB=3, AC=5, AD=9;
CD=12, BD=10, BC=6. Distances are counted directly. -/
def centres : List (Nat × Nat × Nat) :=
  [(3,1,2),(5,1,2),(9,1,2),(12,2,1),(10,2,1),(6,2,1)]
def distance10 (s x : Nat) : Nat :=
  (List.range 4).countP (fun i => s.testBit i && !x.testBit i)
def distance01 (s x : Nat) : Nat := distance10 x s
def centreFeasible (mask : Nat) : Bool :=
  centres.all fun (s,a,b) => decide (distance10 s mask ≤ a ∧ distance01 s mask ≤ b)
def feasibleMasks := (List.range 16).filter centreFeasible

theorem six_centres_witness : feasibleMasks = [1,14] := by decide

theorem six_centres_spectrum : feasibleMasks.map (weight 4) = [1,3] := by decide

end PubSynth

/- Audit of axioms used by every proved statement. -/
#print axioms PubSynth.P4_integer_lower
#print axioms PubSynth.P4_integer_upper
#print axioms PubSynth.P4_integer_count
#print axioms PubSynth.P4_uniform_feasible
#print axioms PubSynth.P4_scaled_fractional_lower
#print axioms PubSynth.P6_integer_lower
#print axioms PubSynth.P6_integer_upper
#print axioms PubSynth.P6_integer_count
#print axioms PubSynth.P6_uniform_feasible
#print axioms PubSynth.P6_scaled_fractional_lower
#print axioms PubSynth.P6dual_integer_lower
#print axioms PubSynth.P6dual_integer_upper
#print axioms PubSynth.P6dual_integer_count
#print axioms PubSynth.P6dual_uniform_feasible
#print axioms PubSynth.P6dual_scaled_fractional_lower
#print axioms PubSynth.C1_integer_lower
#print axioms PubSynth.C1_integer_upper
#print axioms PubSynth.C1_integer_count
#print axioms PubSynth.C1_uniform_feasible
#print axioms PubSynth.C1_scaled_fractional_lower
#print axioms PubSynth.C2_integer_lower
#print axioms PubSynth.C2_integer_upper
#print axioms PubSynth.C2_integer_count
#print axioms PubSynth.C2_uniform_feasible
#print axioms PubSynth.C2_scaled_fractional_lower
#print axioms PubSynth.C3_integer_lower
#print axioms PubSynth.C3_integer_upper
#print axioms PubSynth.C3_integer_count
#print axioms PubSynth.C3_uniform_feasible
#print axioms PubSynth.C3_scaled_fractional_lower
#print axioms PubSynth.C4_integer_lower
#print axioms PubSynth.C4_integer_upper
#print axioms PubSynth.C4_integer_count
#print axioms PubSynth.C4_uniform_feasible
#print axioms PubSynth.C4_scaled_fractional_lower
#print axioms PubSynth.C5_integer_lower
#print axioms PubSynth.C5_integer_upper
#print axioms PubSynth.C5_integer_count
#print axioms PubSynth.C5_uniform_feasible
#print axioms PubSynth.C5_scaled_fractional_lower
#print axioms PubSynth.sorted_potential_separation
#print axioms PubSynth.six_centres_witness
#print axioms PubSynth.six_centres_spectrum
