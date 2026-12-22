import PubLean04BReconstruct
import PubLean04BSmall

namespace PubLean04B
open Finset
open scoped BigOperators

lemma row_card_constant {n : ℕ} (U : Fin n → Finset R) (x : Fin n→ℚ)
    (rows : ∀ r,mass x (row U r)=1) (k:ℕ) (hk:k≠0)
    (hx : x=(fun _=>1/(k:ℚ))) (r:R) : (row U r).card=k := by
  have hr := rows r
  rw [hx] at hr
  simp [mass,div_eq_mul_inv] at hr
  have hkq : (k:ℚ)≠0 := by exact_mod_cast hk
  have he : ((row U r).card:ℚ)=k := by
    exact (mul_inv_eq_iff_eq_mul₀ hkq).mp hr |>.trans (one_mul _)
  exact_mod_cast he

lemma row_perm (U : V→Finset R) (p : Equiv.Perm V) (r:R) :
    row (fun j=>U (p j)) r = (row U r).map p.symm.toEmbedding := by
  ext j
  constructor
  · intro hj
    exact Finset.mem_map.mpr ⟨p j,by simpa [row] using hj,by simp⟩
  · intro hj
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hj
    change p.symm v=j at he
    have h : v=p j := by rw [←he]; simp
    subst v
    simpa [row] using hv

lemma row_image_perm (U : V→Finset R) (p : Equiv.Perm V) :
    univ.image (row (fun j=>U (p j))) =
    (univ.image (row U)).image (Finset.map p.symm.toEmbedding) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro r _
  exact row_perm U p r

def swapPairs : Equiv.Perm V := (Equiv.swap 2 4).trans (Equiv.swap 3 5)

lemma reverse_to_forward : backwardRows.image (Finset.map swapPairs.symm.toEmbedding)=forwardRows := by decide

/-- All six-column peripheral packing systems, under full column rank,
    have uniform weights and a single canonical row set, modulo permutation
    of the six columns. The row set has six distinct rows. -/
theorem peripheral_six_classification (U : V → Finset R) (x : V→ℚ)
    (card : ∀ i,(U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j,i≠j → (U i∩U j).Nonempty)
    (pos : ∀ i,0<x i) (total : mass x univ=2)
    (rows : ∀ r,mass x (row U r)=1) (rank : ColKernelZero U) :
    x=(fun _=>1/3) ∧ ∃ p : Equiv.Perm V, univ.image (row (fun j=>U (p j)))=forwardRows := by
  obtain ⟨hm,hx⟩ := peripheral_six_weights_column_rank U x card inj meet pos total rows rank
  obtain ⟨p,hmatch⟩ := normalize_matching U hm
  let U' : V→Finset R := fun j=>U (p j)
  have hc : ∀ i,(U' i).card=3 := fun i=>card (p i)
  have hi : Function.Injective U' := inj.comp p.injective
  have hmeet : ∀ i j,i≠j → (U' i∩U' j).Nonempty := fun i j h=>meet _ _ (p.injective.ne h)
  have hrc : ∀ r,(row U' r).card=3 := by
    intro r
    rw [show row U' r = row (fun j=>U (p j)) r from rfl,row_perm,Finset.card_map]
    exact row_card_constant U x rows 3 (by decide) hx r
  have hri : Function.Injective (row U') := by
    intro r s he
    apply row_inj_of_rank U (row_rank_of_column_rank U rank)
    change row (fun j=>U (p j)) r = row (fun j=>U (p j)) s at he
    rw [row_perm,row_perm] at he
    exact Finset.map_injective _ he
  refine ⟨hx,?_⟩
  rcases normalized_cycle U' hc hi hmeet hrc hri hmatch with h|h
  · exact ⟨p,h⟩
  · refine ⟨swapPairs.trans p,?_⟩
    change univ.image (row (fun j=>U' (swapPairs j)))=forwardRows
    rw [row_image_perm,h,reverse_to_forward]

/-- At four columns all six pair rows occur and the weights are half. -/
theorem peripheral_four_classification (U : Fin 4 → Finset R) (x : Fin 4→ℚ)
    (card : ∀ i,(U i).card=3) (inj : Function.Injective U)
    (meet : ∀ i j,i≠j → (U i∩U j).Nonempty)
    (pos : ∀ i,0<x i) (total : mass x univ=2)
    (rows : ∀ r,mass x (row U r)=1) :
    x=(fun _=>1/2) ∧ univ.image (row U)=(univ : Finset (Fin 4)).powersetCard 2 := by
  obtain ⟨hn,hx⟩ := peripheral_four_weights U x card inj meet pos total rows
  refine ⟨hx,?_⟩
  apply Finset.Subset.antisymm
  · intro T ht
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_powersetCard.mpr ⟨subset_univ _,row_card_constant U x rows 2 (by decide) hx r⟩
  · intro T ht
    obtain ⟨_,hc⟩ := Finset.mem_powersetCard.mp ht
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
    obtain ⟨r,hr⟩ := meet i j hij
    have hsub : {i,j}⊆row U r := by
      have hh := Finset.mem_inter.mp hr
      simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,row,hh.1,hh.2]
    have he : ({i,j}:Finset (Fin 4))=row U r :=
      eq_of_subset_of_card_le hsub (by rw [row_card_constant U x rows 2 (by decide) hx r,card_pair hij])
    rw [he]
    exact Finset.mem_image_of_mem _ (mem_univ r)
end PubLean04B
