import PubLean04BAlgebra

namespace PubLean04B
open Finset
open scoped BigOperators

lemma isolated_iff_half {n : ℕ} (U : Fin n → Finset R) (x : Fin n → ℚ)
    (pos : ∀ i, 0 < x i) (gram : ∀ i, 2*x i + mass x (neigh U i)=1) (i : Fin n) :
    neigh U i = ∅ ↔ x i=1/2 := by
  constructor
  · intro hn
    have hg := gram i
    simp [hn,mass] at hg
    linarith
  · intro hx
    by_contra hn
    obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have hle := mass_mono x (fun j => (pos j).le) (Finset.singleton_subset_iff.mpr hj)
    have hmass : mass x {j}=x j := by simp [mass]
    rw [hmass] at hle
    linarith [pos j,gram i]

lemma isolated_intersection {n : ℕ} (U : Fin n → Finset R)
    (card : ∀ i, (U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j, i ≠ j → (U i ∩ U j).Nonempty)
    {i j : Fin n} (hne : i≠j) (hn : neigh U i=∅) :
    (U i ∩ U j).card=1 := by
  have hpos : 1 ≤ (U i ∩ U j).card := card_pos.mpr (meet i j hne)
  have hle : (U i ∩ U j).card ≤ 3 := (card_le_card inter_subset_left).trans (card i).le
  have hnot2 : (U i ∩ U j).card ≠ 2 := by
    intro he
    have hm : j∈neigh U i := by simp [neigh,Ne.symm hne,he]
    rw [hn] at hm
    exact not_mem_empty _ hm
  have hnot3 : (U i ∩ U j).card ≠ 3 := by
    intro he
    have eq1 : U i ∩ U j = U i := eq_of_subset_of_card_le inter_subset_left (by rw [he,card])
    have hs : U i ⊆ U j := by rw [←eq1]; exact inter_subset_right
    exact hne (inj (eq_of_subset_of_card_le hs (by rw [card,card])))
  omega

lemma sum_row_cards_at_isolate (U : Fin 6 → Finset R)
    (card : ∀ i, (U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j, i ≠ j → (U i ∩ U j).Nonempty)
    (i : Fin 6) (hi : neigh U i = ∅) :
    (∑ r ∈ U i, ((row U r).card : ℚ)) = 8 := by
  have h := mass_rows U (fun _ => (1:ℚ)) (U i)
  simp [mass] at h
  have he (j : Fin 6) :
      ((U i ∩ U j).card : ℚ) = if j=i then 3 else 1 := by
    by_cases hj : j=i
    · subst j; simp [card]
    · simp [hj,isolated_intersection U card inj meet (Ne.symm hj) hi]
  simp_rw [he] at h
  have hs : (∑ j : Fin 6, if j=i then (3:ℚ) else 1) = 8 := by
    have heq (j : Fin 6) : (if j=i then (3:ℚ) else 1) = 1 + (if j=i then 2 else 0) := by
      by_cases hj : j=i <;> simp [hj] <;> norm_num
    simp_rw [heq,Finset.sum_add_distrib]
    simp <;> norm_num
  rw [hs] at h
  exact h

lemma isolate_forces_second (U : Fin 6 → Finset R) (x : Fin 6 → ℚ)
    (card : ∀ i, (U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j, i ≠ j → (U i ∩ U j).Nonempty)
    (pos : ∀ i, 0 < x i) (rows : ∀ r, mass x (row U r)=1)
    (gram : ∀ i, 2*x i + mass x (neigh U i)=1)
    (i : Fin 6) (hi : neigh U i=∅) :
    ∃ j, j≠i ∧ neigh U j=∅ := by
  have hx := (isolated_iff_half U x pos gram i).mp hi
  have hirow (r:R) (hr:r∈U i) : i∈row U r := by simp [row,hr]
  have low : ∃ r∈U i, (row U r).card < 3 := by
    by_contra! h
    have hh := sum_row_cards_at_isolate U card inj meet i hi
    have hb : (∑ _r ∈ U i, (3:ℚ)) ≤ ∑ r∈U i, ((row U r).card:ℚ) :=
      sum_le_sum (fun r hr => by exact_mod_cast h r hr)
    simp [card] at hb
    linarith
  obtain ⟨r,hr,hlt⟩ := low
  have hrne : row U r ≠ {i} := by
    intro eq
    have hh := rows r
    rw [eq] at hh
    simp [mass,hx] at hh
  have htwo : (row U r).card=2 := by
    have hsub : {i} ⊆ row U r := singleton_subset_iff.mpr (hirow r hr)
    have hstrict : {i} ⊂ row U r := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,Ne.symm hrne⟩
    have hb := card_lt_card hstrict
    simp at hb
    omega
  obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp htwo
  have hit := hirow r hr
  rw [heq] at hit
  simp at hit
  rcases hit with hia|hib
  · subst a
    have hxb := rows r
    rw [heq] at hxb
    simp [mass,hab,hx] at hxb
    exact ⟨b,Ne.symm hab,(isolated_iff_half U x pos gram b).mpr (by linarith)⟩
  · subst b
    have hxa := rows r
    rw [heq] at hxa
    simp [mass,hab,hx] at hxa
    exact ⟨a,hab,(isolated_iff_half U x pos gram a).mpr (by linarith)⟩

/-- If two half-weight columns are isolated, their common row contains no
    additional column. This is purely a consequence of positive weights. -/
lemma common_row_excludes_third {n : ℕ} (U : Fin n → Finset R) (x : Fin n → ℚ)
    (pos : ∀ i, 0 < x i) (rows : ∀ r, mass x (row U r)=1)
    {i j k : Fin n} (hij : i≠j) (hki : k≠i) (hkj : k≠j)
    (hi : x i=1/2) (hj : x j=1/2) (r:R) (hri:r∈U i) (hrj:r∈U j) :
    r∉U k := by
  intro hrk
  have hs : {i,j,k} ⊆ row U r := by
    simp [insert_subset_iff,singleton_subset_iff,row,hri,hrj,hrk]
  have hle := mass_mono x (fun i => (pos i).le) hs
  have hsum : mass x {i,j,k} = x i + x j + x k := by
    simp [mass,hij,Ne.symm hki,Ne.symm hkj,add_assoc]
  rw [hsum,rows] at hle
  linarith [pos k]

end PubLean04B
