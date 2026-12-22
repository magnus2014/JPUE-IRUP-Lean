import PubLean04Paving

namespace PubLean02
open Finset

def slice (v : V) : Finset E := transversals.filter (fun T => v ∈ T)
def piece (v : V) (a : Colored) : Finset E := (badTagged a).filter (fun T => v ∈ T)
def crossing (rest : Finset Colored) (v : V) : ℕ := (rest.filter (fun a => (piece v a).card = 1)).card

lemma slice_card : ∀ v : V, (slice v).card = 4 := by decide
lemma piece_subset (v : V) (a : Colored) : piece v a ⊆ badTagged a := Finset.filter_subset _ _

lemma slice_union (rest : Finset Colored) (cover : rest.biUnion badTagged = transversals) (v : V) :
    rest.biUnion (piece v) = slice v := by
  ext T
  simp only [Finset.mem_biUnion, piece, slice, Finset.mem_filter]
  constructor
  · rintro ⟨a,ha,hT,hv⟩
    exact ⟨cover ▸ Finset.mem_biUnion.mpr ⟨a,ha,hT⟩,hv⟩
  · intro h
    have hb : T ∈ rest.biUnion badTagged := cover.symm ▸ h.1
    obtain ⟨a,ha,hT⟩ := Finset.mem_biUnion.mp hb
    exact ⟨a,ha,hT,h.2⟩

lemma crossing_even (rest : Finset Colored)
    (sizeTwo : ∀ a ∈ rest, (badTagged a).card = 2)
    (pairwise : ∀ a ∈ rest, ∀ b ∈ rest, a ≠ b → Disjoint (badTagged a) (badTagged b))
    (cover : rest.biUnion badTagged = transversals) (v : V) : crossing rest v % 2 = 0 := by
  have hp : rest.toSet.PairwiseDisjoint (piece v) := by
    intro a ha b hb hn
    exact Disjoint.mono (piece_subset v a) (piece_subset v b) (pairwise a ha b hb hn)
  have hs := Finset.card_biUnion hp
  rw [slice_union rest cover v,slice_card] at hs
  have hh : ∀ a ∈ rest, (piece v a).card = (if (piece v a).card = 1 then 1 else 0) + 2 * ((piece v a).card / 2) := by
    intro a ha
    have hle := Finset.card_le_card (piece_subset v a)
    rw [sizeTwo a ha] at hle
    split <;> omega
  have hs' : ∑ a ∈ rest, (piece v a).card = ∑ a ∈ rest, ((if (piece v a).card = 1 then 1 else 0) + 2 * ((piece v a).card / 2)) :=
    Finset.sum_congr rfl hh
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hs'
  have hc : (∑ a ∈ rest, if (piece v a).card = 1 then (1:ℕ) else 0) = crossing rest v := by
    unfold crossing
    rw [←Finset.sum_filter]
    simp
  rw [hc,←hs] at hs'
  omega

-- Only this local lemma examines concrete edge supports and flags.
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma unique_direction : ∀ a : Colored, a.2.card = 2 → (badTagged a).card = 2 →
    ((if (piece 0 a).card = 1 then 1 else 0) : ℕ) +
    (if (piece 2 a).card = 1 then 1 else 0) +
    (if (piece 4 a).card = 1 then 1 else 0) = 1 := by decide

lemma crossing_sum (rest : Finset Colored) (edges : ∀ a ∈ rest, a.2.card = 2)
    (sizeTwo : ∀ a ∈ rest, (badTagged a).card = 2) :
    crossing rest 0 + crossing rest 2 + crossing rest 4 = rest.card := by
  have hc (v : V) : crossing rest v = ∑ a ∈ rest, if (piece v a).card = 1 then (1:ℕ) else 0 := by
    unfold crossing
    rw [←Finset.sum_filter]
    simp
  rw [hc 0,hc 2,hc 4,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  calc
    _ = ∑ _a ∈ rest, (1:ℕ) := Finset.sum_congr rfl (fun a ha => unique_direction a (edges a ha) (sizeTwo a ha))
    _ = _ := by simp

/-- The two possible paving profiles, expressed as six ordered triples. -/
def AllowedProfile (a b c : ℕ) : Prop :=
    (a=4 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b=4 ∧ c=0) ∨ (a=0 ∧ b=0 ∧ c=4) ∨
    (a=2 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=2) ∨ (a=0 ∧ b=2 ∧ c=2)

theorem paving_profiles (B R : Graph)
    (hcB : ∀ e ∈ B, e.card = 2) (hcR : ∀ e ∈ R, e.card = 2)
    (count : B.card + R.card ≤ 6) (pm : selectedTwo ⊆ B ∪ R)
    (bad : ¬∃ T : E, T.card = 3 ∧ Good B R T) :
    AllowedProfile (crossing (remaining B R) 0) (crossing (remaining B R) 2) (crossing (remaining B R) 4) := by
  obtain ⟨hc,hs,hp,heq⟩ := four_domino_paving B R hcB hcR count pm bad
  have edges : ∀ a ∈ remaining B R, a.2.card = 2 := by
    intro a ha
    rcases (remaining_mem B R a).mp ha with ⟨_,h,_⟩|⟨_,h,_⟩
    · exact hcB _ h
    · exact hcR _ h
  have h0 := crossing_even _ hs hp heq 0
  have h2 := crossing_even _ hs hp heq 2
  have h4 := crossing_even _ hs hp heq 4
  have hsum := crossing_sum _ edges hs
  rw [hc] at hsum
  unfold AllowedProfile
  omega

end PubLean02

/- Axiomatic dependency audit. -/
#print axioms PubLean02.slice_card
#print axioms PubLean02.piece_subset
#print axioms PubLean02.slice_union
#print axioms PubLean02.crossing_even
#print axioms PubLean02.unique_direction
#print axioms PubLean02.crossing_sum
#print axioms PubLean02.paving_profiles
#check PubLean02.paving_profiles
