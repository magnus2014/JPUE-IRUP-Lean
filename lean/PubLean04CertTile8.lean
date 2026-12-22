import PubLean04CertBase
namespace PubLean02
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def cert8 : List (Finset Colored × Witness) := [
({(true,{0,1}),(true,{2,3}),(true,{2,4}),(true,{2,5}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{2,4}),(true,{0,1}),(true,{2,3}),(true,{2,4}),(true,{2,5}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{2,5}),(true,{0,1}),(true,{2,3}),(true,{2,4}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{2,4}),(false,{2,5}),(true,{0,1}),(true,{2,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{3,4}),(true,{0,1}),(true,{2,3}),(true,{2,4}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{2,4}),(false,{3,4}),(true,{0,1}),(true,{2,3}),(true,{2,4}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{2,5}),(false,{3,4}),(true,{0,1}),(true,{2,3}),(true,{2,4}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{2,4}),(false,{2,5}),(false,{3,4}),(true,{0,1}),(true,{2,3}),(true,{2,4})}, Witness.triplet {0,1,2}),
({(false,{3,5}),(true,{0,1}),(true,{2,3}),(true,{2,5}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{2,4}),(false,{3,5}),(true,{0,1}),(true,{2,3}),(true,{2,5}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{2,5}),(false,{3,5}),(true,{0,1}),(true,{2,3}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{2,4}),(false,{2,5}),(false,{3,5}),(true,{0,1}),(true,{2,3}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{2,3}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{2,4}),(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{2,3}),(true,{3,4})}, Witness.triplet {0,1,3}),
({(false,{2,5}),(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{2,3}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{2,4}),(false,{2,5}),(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{2,3})}, Witness.triplet {0,1,2})
]
lemma cert8_cover : (colorSets (tileVec 8)).image (fun rest => baseVec 0 ∪ rest) ⊆ (cert8.map Prod.fst).toFinset := by decide
lemma cert8_valid : cert8.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert8_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 8)).image (fun rest => baseVec 0 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert8 (cert8_cover hG) cert8_valid

def cert17 : List (Finset Colored × Witness) := [
({(false,{2,3}),(true,{0,1}),(true,{2,4}),(true,{2,5}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{2,3}),(false,{2,4}),(true,{0,1}),(true,{2,4}),(true,{2,5}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{2,3}),(false,{2,5}),(true,{0,1}),(true,{2,4}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{2,3}),(false,{2,4}),(false,{2,5}),(true,{0,1}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{2,3}),(false,{3,4}),(true,{0,1}),(true,{2,4}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{2,3}),(false,{2,4}),(false,{3,4}),(true,{0,1}),(true,{2,4}),(true,{3,4})}, Witness.triplet {0,1,4}),
({(false,{2,3}),(false,{2,5}),(false,{3,4}),(true,{0,1}),(true,{2,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{2,3}),(false,{2,4}),(false,{2,5}),(false,{3,4}),(true,{0,1}),(true,{2,4})}, Witness.triplet {0,1,2}),
({(false,{2,3}),(false,{3,5}),(true,{0,1}),(true,{2,5}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{2,3}),(false,{2,4}),(false,{3,5}),(true,{0,1}),(true,{2,5}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{2,3}),(false,{2,5}),(false,{3,5}),(true,{0,1}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,1,5}),
({(false,{2,3}),(false,{2,4}),(false,{2,5}),(false,{3,5}),(true,{0,1}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{2,3}),(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{2,3}),(false,{2,4}),(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{3,4})}, Witness.triplet {0,1,3}),
({(false,{2,3}),(false,{2,5}),(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{2,3}),(false,{2,4}),(false,{2,5}),(false,{3,4}),(false,{3,5}),(true,{0,1})}, Witness.triplet {0,1,2})
]
lemma cert17_cover : (colorSets (tileVec 8)).image (fun rest => baseVec 1 ∪ rest) ⊆ (cert17.map Prod.fst).toFinset := by decide
lemma cert17_valid : cert17.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert17_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 8)).image (fun rest => baseVec 1 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert17 (cert17_cover hG) cert17_valid

def cert26 : List (Finset Colored × Witness) := [
({(false,{0,1}),(true,{2,3}),(true,{2,4}),(true,{2,5}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,4}),(true,{2,3}),(true,{2,4}),(true,{2,5}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,5}),(true,{2,3}),(true,{2,4}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,4}),(false,{2,5}),(true,{2,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{3,4}),(true,{2,3}),(true,{2,4}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,4}),(false,{3,4}),(true,{2,3}),(true,{2,4}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,5}),(false,{3,4}),(true,{2,3}),(true,{2,4}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,4}),(false,{2,5}),(false,{3,4}),(true,{2,3}),(true,{2,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{3,5}),(true,{2,3}),(true,{2,5}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,4}),(false,{3,5}),(true,{2,3}),(true,{2,5}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,5}),(false,{3,5}),(true,{2,3}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,4}),(false,{2,5}),(false,{3,5}),(true,{2,3}),(true,{2,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{3,4}),(false,{3,5}),(true,{2,3}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,4}),(false,{3,4}),(false,{3,5}),(true,{2,3}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,5}),(false,{3,4}),(false,{3,5}),(true,{2,3}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,4}),(false,{2,5}),(false,{3,4}),(false,{3,5}),(true,{2,3})}, Witness.triplet {0,2,3})
]
lemma cert26_cover : (colorSets (tileVec 8)).image (fun rest => baseVec 2 ∪ rest) ⊆ (cert26.map Prod.fst).toFinset := by decide
lemma cert26_valid : cert26.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert26_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 8)).image (fun rest => baseVec 2 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert26 (cert26_cover hG) cert26_valid

def cert35 : List (Finset Colored × Witness) := [
({(false,{0,1}),(false,{2,3}),(true,{2,4}),(true,{2,5}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,4}),(true,{2,4}),(true,{2,5}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,5}),(true,{2,4}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,4}),(false,{2,5}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{3,4}),(true,{2,4}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,4}),(false,{3,4}),(true,{2,4}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,5}),(false,{3,4}),(true,{2,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,4}),(false,{2,5}),(false,{3,4}),(true,{2,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{3,5}),(true,{2,5}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,4}),(false,{3,5}),(true,{2,5}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,5}),(false,{3,5}),(true,{2,5}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,4}),(false,{2,5}),(false,{3,5}),(true,{2,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{3,4}),(false,{3,5}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,4}),(false,{3,4}),(false,{3,5}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,5}),(false,{3,4}),(false,{3,5}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,4}),(false,{2,5}),(false,{3,4}),(false,{3,5})}, Witness.triplet {0,4,5})
]
lemma cert35_cover : (colorSets (tileVec 8)).image (fun rest => baseVec 3 ∪ rest) ⊆ (cert35.map Prod.fst).toFinset := by decide
lemma cert35_valid : cert35.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert35_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 8)).image (fun rest => baseVec 3 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert35 (cert35_cover hG) cert35_valid
end PubLean02
