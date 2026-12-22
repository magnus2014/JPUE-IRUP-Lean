import PubLean04CertBase
namespace PubLean02
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def cert5 : List (Finset Colored × Witness) := [
({(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,4}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{0,5}),(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{1,4}),(true,{0,1}),(true,{0,4}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{1,4}),(true,{0,1}),(true,{0,4}),(true,{1,4}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{1,4}),(true,{0,1}),(true,{0,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{0,5}),(false,{1,4}),(true,{0,1}),(true,{0,4}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{1,5}),(true,{0,1}),(true,{0,5}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{1,5}),(true,{0,1}),(true,{0,5}),(true,{1,4}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{1,5}),(true,{0,1}),(true,{0,5}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{0,5}),(false,{1,5}),(true,{0,1}),(true,{0,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{1,4}),(false,{1,5}),(true,{0,1}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{1,4}),(false,{1,5}),(true,{0,1}),(true,{1,4}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{1,4}),(false,{1,5}),(true,{0,1}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{0,5}),(false,{1,4}),(false,{1,5}),(true,{0,1}),(true,{2,3})}, Witness.triplet {0,1,2})
]
lemma cert5_cover : (colorSets (tileVec 5)).image (fun rest => baseVec 0 ∪ rest) ⊆ (cert5.map Prod.fst).toFinset := by decide
lemma cert5_valid : cert5.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert5_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 5)).image (fun rest => baseVec 0 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert5 (cert5_cover hG) cert5_valid

def cert14 : List (Finset Colored × Witness) := [
({(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,4})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{0,5}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{0,5})}, Witness.triplet {0,1,2}),
({(false,{1,4}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{1,4}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{1,4})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{1,4}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{0,5}),(false,{1,4}),(false,{2,3}),(true,{0,1}),(true,{0,4})}, Witness.triplet {0,1,2}),
({(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{0,5}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{0,5}),(true,{1,4})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{0,5}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{0,5}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{0,5})}, Witness.triplet {0,1,2}),
({(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{1,4})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{0,5}),(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{0,1})}, Witness.triplet {0,1,2})
]
lemma cert14_cover : (colorSets (tileVec 5)).image (fun rest => baseVec 1 ∪ rest) ⊆ (cert14.map Prod.fst).toFinset := by decide
lemma cert14_valid : cert14.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert14_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 5)).image (fun rest => baseVec 1 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert14 (cert14_cover hG) cert14_valid

def cert23 : List (Finset Colored × Witness) := [
({(false,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(true,{0,4}),(true,{0,5}),(true,{1,4}),(true,{2,3})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,5}),(true,{0,4}),(true,{0,5}),(true,{1,5}),(true,{2,3})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(true,{0,4}),(true,{0,5}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,4}),(true,{0,4}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,4}),(true,{0,4}),(true,{1,4}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,5}),(false,{1,4}),(true,{0,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{1,4}),(true,{0,4}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,5}),(true,{0,5}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,5}),(true,{0,5}),(true,{1,4}),(true,{2,3})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{1,5}),(true,{0,5}),(true,{1,5}),(true,{2,3})}, Witness.triplet {2,3,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{1,5}),(true,{0,5}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,4}),(false,{1,5}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,4}),(false,{1,4}),(false,{1,5}),(true,{1,4}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,5}),(false,{1,4}),(false,{1,5}),(true,{1,5}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{1,4}),(false,{1,5}),(true,{2,3})}, Witness.triplet {0,2,3})
]
lemma cert23_cover : (colorSets (tileVec 5)).image (fun rest => baseVec 2 ∪ rest) ⊆ (cert23.map Prod.fst).toFinset := by decide
lemma cert23_valid : cert23.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert23_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 5)).image (fun rest => baseVec 2 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert23 (cert23_cover hG) cert23_valid

def cert32 : List (Finset Colored × Witness) := [
({(false,{0,1}),(false,{2,3}),(true,{0,4}),(true,{0,5}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{2,3}),(true,{0,4}),(true,{0,5}),(true,{1,4})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{2,3}),(true,{0,4}),(true,{0,5}),(true,{1,5})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{2,3}),(true,{0,4}),(true,{0,5})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{1,4}),(false,{2,3}),(true,{0,4}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,4}),(false,{2,3}),(true,{0,4}),(true,{1,4})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{1,4}),(false,{2,3}),(true,{0,4}),(true,{1,5})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{1,4}),(false,{2,3}),(true,{0,4})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{1,5}),(false,{2,3}),(true,{0,5}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,5}),(false,{2,3}),(true,{0,5}),(true,{1,4})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{1,5}),(false,{2,3}),(true,{0,5}),(true,{1,5})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{1,5}),(false,{2,3}),(true,{0,5})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{1,4})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{1,5})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{1,4}),(false,{1,5}),(false,{2,3})}, Witness.triplet {2,4,5})
]
lemma cert32_cover : (colorSets (tileVec 5)).image (fun rest => baseVec 3 ∪ rest) ⊆ (cert32.map Prod.fst).toFinset := by decide
lemma cert32_valid : cert32.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert32_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 5)).image (fun rest => baseVec 3 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert32 (cert32_cover hG) cert32_valid
end PubLean02
