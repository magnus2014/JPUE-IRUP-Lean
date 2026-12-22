import PubLean05Final

namespace PubLean05
open Finset
lemma peripheral_rows_card : P4Rows.card=6 ∧ P6Rows.card=6 ∧ P6DualRows.card=6 := by decide
lemma central_rows_card (k:Fin 5) : (CRows k).card=6 := by fin_cases k <;> decide
lemma central_unit_count (k:Fin 5) :
    ((CRows k).filter (fun r=>r.2=1)).card=(![4,6,3,2,0] : Fin 5→ℕ) k := by fin_cases k <;> decide
lemma central_unit_count_injective : Function.Injective (fun k:Fin 5=>((CRows k).filter (fun r=>r.2=1)).card) := by
  intro i j h
  dsimp only at h
  rw [central_unit_count,central_unit_count] at h
  fin_cases i <;> fin_cases j <;> simp at h ⊢
lemma rhs_count_relabel (S:Finset (E×ℤ)) (p:Equiv.Perm V) :
    (((S.image (fun r=>(r.1.map p.toEmbedding,r.2))).filter (fun r=>r.2=1))).card=
      (S.filter (fun r=>r.2=1)).card := by
  rw [Finset.filter_image]
  apply Finset.card_image_of_injective
  intro a b h
  have hh := Prod.mk.inj h
  exact Prod.ext (Finset.map_injective _ hh.1) hh.2

theorem central_representatives_distinct (i j:Fin 5) (p:Equiv.Perm V)
    (h:(CRows i).image (fun r=>(r.1.map p.toEmbedding,r.2))=CRows j) : i=j := by
  have hh := rhs_count_relabel (CRows i) p
  rw [h] at hh
  exact central_unit_count_injective hh.symm
end PubLean05
