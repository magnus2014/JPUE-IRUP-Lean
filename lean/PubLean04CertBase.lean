import PubLean04Local

namespace PubLean02
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- Canonical colored representatives C1,...,C5 in this order. -/
def graphRep : Fin 5 → Finset Colored := ![{(false,{0,4}),(false,{0,5}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{4,5})},{(true,{0,1}),(true,{0,2}),(true,{1,2}),(true,{3,4}),(true,{3,5}),(true,{4,5})},{(false,{0,3}),(false,{0,4}),(false,{1,2}),(true,{0,1}),(true,{0,2}),(true,{3,4})},{(false,{0,3}),(false,{0,4}),(false,{0,5}),(false,{1,2}),(true,{0,1}),(true,{0,2})},{(false,{0,1}),(false,{0,2}),(false,{1,2}),(false,{3,4}),(false,{3,5}),(false,{4,5})}]

def baseVec : Fin 4 → Finset Colored := ![{(true,{0,1}),(true,{2,3})},{(false,{2,3}),(true,{0,1})},{(false,{0,1}),(true,{2,3})},{(false,{0,1}),(false,{2,3})}]
def tileVec : Fin 9 → Finset (Finset E) := ![{{{1,3,4},{1,3,5}},{{1,2,4},{1,2,5}},{{0,3,4},{0,3,5}},{{0,2,4},{0,2,5}}},{{{1,3,4},{1,3,5}},{{1,2,4},{1,2,5}},{{0,2,5},{0,3,5}},{{0,2,4},{0,3,4}}},{{{1,3,4},{1,3,5}},{{0,3,4},{0,3,5}},{{0,2,5},{1,2,5}},{{0,2,4},{1,2,4}}},{{{1,2,4},{1,2,5}},{{0,2,4},{0,2,5}},{{0,3,5},{1,3,5}},{{0,3,4},{1,3,4}}},{{{1,2,5},{1,3,5}},{{1,2,4},{1,3,4}},{{0,3,4},{0,3,5}},{{0,2,4},{0,2,5}}},{{{1,2,5},{1,3,5}},{{1,2,4},{1,3,4}},{{0,2,5},{0,3,5}},{{0,2,4},{0,3,4}}},{{{1,2,5},{1,3,5}},{{0,2,5},{0,3,5}},{{0,3,4},{1,3,4}},{{0,2,4},{1,2,4}}},{{{1,2,4},{1,3,4}},{{0,2,4},{0,3,4}},{{0,3,5},{1,3,5}},{{0,2,5},{1,2,5}}},{{{0,3,5},{1,3,5}},{{0,3,4},{1,3,4}},{{0,2,5},{1,2,5}},{{0,2,4},{1,2,4}}}]

lemma base_vec_exact : (univ : Finset (Fin 4)).image baseVec = baseChoices := by decide
lemma tile_vec_exact : (univ : Finset (Fin 9)).image tileVec = cubeTilings := by decide

inductive Witness where
  | triplet (T : E)
  | kernel (z : V → ℤ) (i : V)
  | iso (p q : V → V) (k : Fin 5)

def Valid (G : Finset Colored) (w : Witness) : Prop := match w with
  | .triplet T => T.card = 3 ∧ ∀ a ∈ G, if a.1 then ¬ a.2 ⊆ Tᶜ else ¬ a.2 ⊆ T
  | .kernel z i => (∑ j, z j) = 0 ∧ z i ≠ 0 ∧ ∀ a ∈ G, (∑ j ∈ a.2, z j) = 0
  | .iso p q k => (∀ i, q (p i) = i ∧ p (q i) = i) ∧ G.image (fun a => (a.1,a.2.image p)) = graphRep k
instance (G : Finset Colored) (w : Witness) : Decidable (Valid G w) := by
  cases w <;> unfold Valid <;> infer_instance


lemma cover_of_list (G : Finset Colored) (L : List (Finset Colored × Witness))
    (h : G ∈ (L.map Prod.fst).toFinset)
    (hv : L.all (fun p => decide (Valid p.1 p.2)) = true) : ∃ w, Valid G w := by
  rw [List.mem_toFinset, List.mem_map] at h
  obtain ⟨⟨F,w⟩,hm,hEq⟩ := h
  change F = G at hEq
  subst F
  exact ⟨w,of_decide_eq_true (List.all_eq_true.mp hv _ hm)⟩
end PubLean02
