import PubLean04BIsolation

namespace PubLean04B
open Finset
open scoped BigOperators

theorem peripheral_four_weights (U : Fin 4 → Finset R) (x : Fin 4 → ℚ)
    (card : ∀ i, (U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j, i ≠ j → (U i ∩ U j).Nonempty)
    (pos : ∀ i, 0 < x i) (total : mass x univ=2)
    (rows : ∀ r, mass x (row U r)=1) :
    (∀ i, neigh U i=∅) ∧ x=(fun _=>1/2) := by
  have gram : ∀ i, 2*x i + mass x (neigh U i)=1 := gram_equation U x card inj meet total rows
  have hn (i:Fin 4) : neigh U i=∅ := by
    have := degree_bound U x pos total gram i
    apply Finset.card_eq_zero.mp
    omega
  exact ⟨hn,funext (fun i => (isolated_iff_half U x pos gram i).mp (hn i))⟩

lemma degree_at_most_one_weights {n : ℕ} (U : Fin n → Finset R) (x : Fin n → ℚ)
    (pos : ∀ i, 0 < x i) (gram : ∀ i, 2*x i + mass x (neigh U i)=1)
    (deg : ∀ i, (neigh U i).card≤1) (i : Fin n) : x i=1/2 ∨ x i=1/3 := by
  by_cases he : neigh U i=∅
  · exact Or.inl ((isolated_iff_half U x pos gram i).mp he)
  · have hc : (neigh U i).card=1 := by
      have := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      have := deg i
      omega
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
    have hmem : j∈neigh U i := by rw [hj]; simp
    have hback : i∈neigh U j := (neigh_symm U i j).mp hmem
    have hj' : neigh U j={i} := by
      symm
      exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hback) (by simpa using deg j)
    have h1 := gram i
    have h2 := gram j
    rw [hj] at h1
    rw [hj'] at h2
    simp [mass] at h1 h2
    right; linarith

lemma sum_row_cards_at_isolate_gen {n : ℕ} (U : Fin n → Finset R)
    (card : ∀ i, (U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j, i ≠ j → (U i ∩ U j).Nonempty)
    (i : Fin n) (hi : neigh U i = ∅) :
    (∑ r ∈ U i, ((row U r).card : ℚ)) = (n:ℚ)+2 := by
  have h := mass_rows U (fun _ => (1:ℚ)) (U i)
  simp [mass] at h
  have he (j : Fin n) :
      ((U i ∩ U j).card : ℚ) = 1 + (if j=i then 2 else 0) := by
    by_cases hj : j=i
    · subst j; norm_num [card]
    · simp [hj,isolated_intersection U card inj meet (Ne.symm hj) hi]
  simp_rw [he,Finset.sum_add_distrib] at h
  simpa using h

/-- No five-column peripheral system: an isolated half-weight column sees
    at most two columns per row when every weight is at least one third.
    Its incidence count would be seven, but three rows can carry at most six. -/
theorem peripheral_five_impossible (U : Fin 5 → Finset R) (x : Fin 5 → ℚ)
    (card : ∀ i, (U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j, i ≠ j → (U i ∩ U j).Nonempty)
    (pos : ∀ i, 0 < x i) (total : mass x univ=2)
    (rows : ∀ r, mass x (row U r)=1) : False := by
  have gram : ∀ i, 2*x i + mass x (neigh U i)=1 := gram_equation U x card inj meet total rows
  have deg (i:Fin 5) : (neigh U i).card≤1 := by
    have := degree_bound U x pos total gram i
    omega
  have wc := degree_at_most_one_weights U x pos gram deg
  have wl (i:Fin 5) : 1/3 ≤ x i := by rcases wc i with h|h <;> rw [h] <;> norm_num
  have hhalf : ∃ i, x i=1/2 := by
    by_contra! h
    have hall (i:Fin 5) : x i=1/3 := (wc i).resolve_left (h i)
    simp [mass,hall] at total
    norm_num at total
  obtain ⟨i,hi⟩ := hhalf
  have hiso := (isolated_iff_half U x pos gram i).mpr hi
  have hc := sum_row_cards_at_isolate_gen U card inj meet i hiso
  have hcard (r:R) (hr:r∈U i) : (row U r).card≤2 := by
    have hmem : i∈row U r := by simp [row,hr]
    have hsub : (∑ j ∈ (row U r).erase i, (1/3:ℚ)) ≤ mass x ((row U r).erase i) :=
      sum_le_sum (fun j _ => wl j)
    have hsum : mass x ((row U r).erase i)+x i = mass x (row U r) :=
      Finset.sum_erase_add _ _ hmem
    rw [hi,rows] at hsum
    simp only [Finset.sum_const,nsmul_eq_mul] at hsub
    have he := Finset.card_erase_add_one hmem
    have hle : ((row U r).erase i).card ≤ 1 := by
      by_contra hn
      have hN : 2 ≤ ((row U r).erase i).card := by omega
      have hQ : (2:ℚ) ≤ (((row U r).erase i).card:ℚ) := by exact_mod_cast hN
      linarith
    omega
  have hbound : (∑ r ∈ U i, ((row U r).card:ℚ)) ≤ ∑ _r ∈ U i, (2:ℚ) :=
    sum_le_sum (fun r hr => by exact_mod_cast hcard r hr)
  simp [card] at hbound
  norm_num at hc
  linarith

end PubLean04B
