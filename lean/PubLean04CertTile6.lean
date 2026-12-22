import PubLean04CertBase
namespace PubLean02
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def cert6 : List (Finset Colored × Witness) := [
({(true,{0,1}),(true,{0,4}),(true,{1,4}),(true,{2,3}),(true,{2,5}),(true,{3,5})}, Witness.iso ![5,4,2,1,3,0] ![5,3,2,4,1,0] 1),
({(false,{2,4}),(true,{0,1}),(true,{0,4}),(true,{1,4}),(true,{2,3}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{3,4}),(true,{0,1}),(true,{0,4}),(true,{1,4}),(true,{2,3}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{2,4}),(false,{3,4}),(true,{0,1}),(true,{0,4}),(true,{1,4}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(true,{0,1}),(true,{0,4}),(true,{2,3}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,5}),(false,{2,4}),(true,{0,1}),(true,{0,4}),(true,{2,3}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{3,4}),(true,{0,1}),(true,{0,4}),(true,{2,3}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{0,5}),(false,{2,4}),(false,{3,4}),(true,{0,1}),(true,{0,4}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{1,5}),(true,{0,1}),(true,{1,4}),(true,{2,3}),(true,{2,5}),(true,{3,5})}, Witness.triplet {1,2,3}),
({(false,{1,5}),(false,{2,4}),(true,{0,1}),(true,{1,4}),(true,{2,3}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{1,5}),(false,{3,4}),(true,{0,1}),(true,{1,4}),(true,{2,3}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{1,5}),(false,{2,4}),(false,{3,4}),(true,{0,1}),(true,{1,4}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{1,5}),(true,{0,1}),(true,{2,3}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,5}),(false,{1,5}),(false,{2,4}),(true,{0,1}),(true,{2,3}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{1,5}),(false,{3,4}),(true,{0,1}),(true,{2,3}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{0,5}),(false,{1,5}),(false,{2,4}),(false,{3,4}),(true,{0,1}),(true,{2,3})}, Witness.triplet {0,1,2})
]
lemma cert6_cover : (colorSets (tileVec 6)).image (fun rest => baseVec 0 ∪ rest) ⊆ (cert6.map Prod.fst).toFinset := by decide
lemma cert6_valid : cert6.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert6_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 6)).image (fun rest => baseVec 0 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert6 (cert6_cover hG) cert6_valid

def cert15 : List (Finset Colored × Witness) := [
({(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{1,4}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,1,5}),
({(false,{2,3}),(false,{2,4}),(true,{0,1}),(true,{0,4}),(true,{1,4}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{2,3}),(false,{3,4}),(true,{0,1}),(true,{0,4}),(true,{1,4}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{2,3}),(false,{2,4}),(false,{3,4}),(true,{0,1}),(true,{0,4}),(true,{1,4})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{2,5}),(true,{3,5})}, Witness.triplet {1,4,5}),
({(false,{0,5}),(false,{2,3}),(false,{2,4}),(true,{0,1}),(true,{0,4}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{2,3}),(false,{3,4}),(true,{0,1}),(true,{0,4}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{0,5}),(false,{2,3}),(false,{2,4}),(false,{3,4}),(true,{0,1}),(true,{0,4})}, Witness.triplet {0,1,2}),
({(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{1,4}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{1,5}),(false,{2,3}),(false,{2,4}),(true,{0,1}),(true,{1,4}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{1,5}),(false,{2,3}),(false,{3,4}),(true,{0,1}),(true,{1,4}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{1,5}),(false,{2,3}),(false,{2,4}),(false,{3,4}),(true,{0,1}),(true,{1,4})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{2,5}),(true,{3,5})}, Witness.iso ![4,3,2,1,5,0] ![5,3,2,1,0,4] 2),
({(false,{0,5}),(false,{1,5}),(false,{2,3}),(false,{2,4}),(true,{0,1}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{1,5}),(false,{2,3}),(false,{3,4}),(true,{0,1}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{0,5}),(false,{1,5}),(false,{2,3}),(false,{2,4}),(false,{3,4}),(true,{0,1})}, Witness.triplet {0,1,2})
]
lemma cert15_cover : (colorSets (tileVec 6)).image (fun rest => baseVec 1 ∪ rest) ⊆ (cert15.map Prod.fst).toFinset := by decide
lemma cert15_valid : cert15.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert15_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 6)).image (fun rest => baseVec 1 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert15 (cert15_cover hG) cert15_valid

def cert24 : List (Finset Colored × Witness) := [
({(false,{0,1}),(true,{0,4}),(true,{1,4}),(true,{2,3}),(true,{2,5}),(true,{3,5})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{2,4}),(true,{0,4}),(true,{1,4}),(true,{2,3}),(true,{2,5})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{3,4}),(true,{0,4}),(true,{1,4}),(true,{2,3}),(true,{3,5})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{2,4}),(false,{3,4}),(true,{0,4}),(true,{1,4}),(true,{2,3})}, Witness.iso ![2,1,4,3,0,5] ![4,1,0,3,2,5] 2),
({(false,{0,1}),(false,{0,5}),(true,{0,4}),(true,{2,3}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,5}),(false,{2,4}),(true,{0,4}),(true,{2,3}),(true,{2,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,5}),(false,{3,4}),(true,{0,4}),(true,{2,3}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,5}),(false,{2,4}),(false,{3,4}),(true,{0,4}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,5}),(true,{1,4}),(true,{2,3}),(true,{2,5}),(true,{3,5})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{1,5}),(false,{2,4}),(true,{1,4}),(true,{2,3}),(true,{2,5})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{1,5}),(false,{3,4}),(true,{1,4}),(true,{2,3}),(true,{3,5})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{1,5}),(false,{2,4}),(false,{3,4}),(true,{1,4}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,5}),(false,{1,5}),(true,{2,3}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,5}),(false,{1,5}),(false,{2,4}),(true,{2,3}),(true,{2,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,5}),(false,{1,5}),(false,{3,4}),(true,{2,3}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,5}),(false,{1,5}),(false,{2,4}),(false,{3,4}),(true,{2,3})}, Witness.triplet {0,2,3})
]
lemma cert24_cover : (colorSets (tileVec 6)).image (fun rest => baseVec 2 ∪ rest) ⊆ (cert24.map Prod.fst).toFinset := by decide
lemma cert24_valid : cert24.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert24_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 6)).image (fun rest => baseVec 2 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert24 (cert24_cover hG) cert24_valid

def cert33 : List (Finset Colored × Witness) := [
({(false,{0,1}),(false,{2,3}),(true,{0,4}),(true,{1,4}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,4}),(true,{0,4}),(true,{1,4}),(true,{2,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{3,4}),(true,{0,4}),(true,{1,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,4}),(false,{3,4}),(true,{0,4}),(true,{1,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{2,3}),(true,{0,4}),(true,{2,5}),(true,{3,5})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{2,3}),(false,{2,4}),(true,{0,4}),(true,{2,5})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{2,3}),(false,{3,4}),(true,{0,4}),(true,{3,5})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{2,3}),(false,{2,4}),(false,{3,4}),(true,{0,4})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{1,5}),(false,{2,3}),(true,{1,4}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,5}),(false,{2,3}),(false,{2,4}),(true,{1,4}),(true,{2,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,5}),(false,{2,3}),(false,{3,4}),(true,{1,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,5}),(false,{2,3}),(false,{2,4}),(false,{3,4}),(true,{1,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{1,5}),(false,{2,3}),(true,{2,5}),(true,{3,5})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{1,5}),(false,{2,3}),(false,{2,4}),(true,{2,5})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{1,5}),(false,{2,3}),(false,{3,4}),(true,{3,5})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{1,5}),(false,{2,3}),(false,{2,4}),(false,{3,4})}, Witness.iso ![2,1,5,4,3,0] ![5,1,0,4,3,2] 4)
]
lemma cert33_cover : (colorSets (tileVec 6)).image (fun rest => baseVec 3 ∪ rest) ⊆ (cert33.map Prod.fst).toFinset := by decide
lemma cert33_valid : cert33.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert33_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 6)).image (fun rest => baseVec 3 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert33 (cert33_cover hG) cert33_valid
end PubLean02
