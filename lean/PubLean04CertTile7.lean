import PubLean04CertBase
namespace PubLean02
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def cert7 : List (Finset Colored × Witness) := [
({(true,{0,1}),(true,{0,5}),(true,{1,5}),(true,{2,3}),(true,{2,4}),(true,{3,4})}, Witness.iso ![2,1,5,4,3,0] ![5,1,0,4,3,2] 1),
({(false,{2,5}),(true,{0,1}),(true,{0,5}),(true,{1,5}),(true,{2,3}),(true,{2,4})}, Witness.triplet {0,1,2}),
({(false,{3,5}),(true,{0,1}),(true,{0,5}),(true,{1,5}),(true,{2,3}),(true,{3,4})}, Witness.triplet {0,1,3}),
({(false,{2,5}),(false,{3,5}),(true,{0,1}),(true,{0,5}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(true,{0,1}),(true,{0,5}),(true,{2,3}),(true,{2,4}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{0,4}),(false,{2,5}),(true,{0,1}),(true,{0,5}),(true,{2,3}),(true,{2,4})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{3,5}),(true,{0,1}),(true,{0,5}),(true,{2,3}),(true,{3,4})}, Witness.triplet {0,1,3}),
({(false,{0,4}),(false,{2,5}),(false,{3,5}),(true,{0,1}),(true,{0,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{1,4}),(true,{0,1}),(true,{1,5}),(true,{2,3}),(true,{2,4}),(true,{3,4})}, Witness.triplet {1,2,3}),
({(false,{1,4}),(false,{2,5}),(true,{0,1}),(true,{1,5}),(true,{2,3}),(true,{2,4})}, Witness.triplet {0,1,2}),
({(false,{1,4}),(false,{3,5}),(true,{0,1}),(true,{1,5}),(true,{2,3}),(true,{3,4})}, Witness.triplet {0,1,3}),
({(false,{1,4}),(false,{2,5}),(false,{3,5}),(true,{0,1}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{1,4}),(true,{0,1}),(true,{2,3}),(true,{2,4}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{0,4}),(false,{1,4}),(false,{2,5}),(true,{0,1}),(true,{2,3}),(true,{2,4})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{1,4}),(false,{3,5}),(true,{0,1}),(true,{2,3}),(true,{3,4})}, Witness.triplet {0,1,3}),
({(false,{0,4}),(false,{1,4}),(false,{2,5}),(false,{3,5}),(true,{0,1}),(true,{2,3})}, Witness.triplet {0,1,2})
]
lemma cert7_cover : (colorSets (tileVec 7)).image (fun rest => baseVec 0 ∪ rest) ⊆ (cert7.map Prod.fst).toFinset := by decide
lemma cert7_valid : cert7.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert7_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 7)).image (fun rest => baseVec 0 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert7 (cert7_cover hG) cert7_valid

def cert16 : List (Finset Colored × Witness) := [
({(false,{2,3}),(true,{0,1}),(true,{0,5}),(true,{1,5}),(true,{2,4}),(true,{3,4})}, Witness.triplet {0,1,4}),
({(false,{2,3}),(false,{2,5}),(true,{0,1}),(true,{0,5}),(true,{1,5}),(true,{2,4})}, Witness.triplet {0,1,2}),
({(false,{2,3}),(false,{3,5}),(true,{0,1}),(true,{0,5}),(true,{1,5}),(true,{3,4})}, Witness.triplet {0,1,3}),
({(false,{2,3}),(false,{2,5}),(false,{3,5}),(true,{0,1}),(true,{0,5}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{2,3}),(true,{0,1}),(true,{0,5}),(true,{2,4}),(true,{3,4})}, Witness.triplet {1,4,5}),
({(false,{0,4}),(false,{2,3}),(false,{2,5}),(true,{0,1}),(true,{0,5}),(true,{2,4})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{2,3}),(false,{3,5}),(true,{0,1}),(true,{0,5}),(true,{3,4})}, Witness.triplet {0,1,3}),
({(false,{0,4}),(false,{2,3}),(false,{2,5}),(false,{3,5}),(true,{0,1}),(true,{0,5})}, Witness.triplet {0,1,2}),
({(false,{1,4}),(false,{2,3}),(true,{0,1}),(true,{1,5}),(true,{2,4}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{1,4}),(false,{2,3}),(false,{2,5}),(true,{0,1}),(true,{1,5}),(true,{2,4})}, Witness.triplet {0,1,2}),
({(false,{1,4}),(false,{2,3}),(false,{3,5}),(true,{0,1}),(true,{1,5}),(true,{3,4})}, Witness.triplet {0,1,3}),
({(false,{1,4}),(false,{2,3}),(false,{2,5}),(false,{3,5}),(true,{0,1}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{1,4}),(false,{2,3}),(true,{0,1}),(true,{2,4}),(true,{3,4})}, Witness.iso ![4,3,2,1,0,5] ![4,3,2,1,0,5] 2),
({(false,{0,4}),(false,{1,4}),(false,{2,3}),(false,{2,5}),(true,{0,1}),(true,{2,4})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{1,4}),(false,{2,3}),(false,{3,5}),(true,{0,1}),(true,{3,4})}, Witness.triplet {0,1,3}),
({(false,{0,4}),(false,{1,4}),(false,{2,3}),(false,{2,5}),(false,{3,5}),(true,{0,1})}, Witness.triplet {0,1,2})
]
lemma cert16_cover : (colorSets (tileVec 7)).image (fun rest => baseVec 1 ∪ rest) ⊆ (cert16.map Prod.fst).toFinset := by decide
lemma cert16_valid : cert16.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert16_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 7)).image (fun rest => baseVec 1 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert16 (cert16_cover hG) cert16_valid

def cert25 : List (Finset Colored × Witness) := [
({(false,{0,1}),(true,{0,5}),(true,{1,5}),(true,{2,3}),(true,{2,4}),(true,{3,4})}, Witness.triplet {2,3,5}),
({(false,{0,1}),(false,{2,5}),(true,{0,5}),(true,{1,5}),(true,{2,3}),(true,{2,4})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{3,5}),(true,{0,5}),(true,{1,5}),(true,{2,3}),(true,{3,4})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{2,5}),(false,{3,5}),(true,{0,5}),(true,{1,5}),(true,{2,3})}, Witness.iso ![2,1,4,3,5,0] ![5,1,0,3,2,4] 2),
({(false,{0,1}),(false,{0,4}),(true,{0,5}),(true,{2,3}),(true,{2,4}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,4}),(false,{2,5}),(true,{0,5}),(true,{2,3}),(true,{2,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,4}),(false,{3,5}),(true,{0,5}),(true,{2,3}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,4}),(false,{2,5}),(false,{3,5}),(true,{0,5}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,4}),(true,{1,5}),(true,{2,3}),(true,{2,4}),(true,{3,4})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{1,4}),(false,{2,5}),(true,{1,5}),(true,{2,3}),(true,{2,4})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{1,4}),(false,{3,5}),(true,{1,5}),(true,{2,3}),(true,{3,4})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{1,4}),(false,{2,5}),(false,{3,5}),(true,{1,5}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,4}),(false,{1,4}),(true,{2,3}),(true,{2,4}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,4}),(false,{1,4}),(false,{2,5}),(true,{2,3}),(true,{2,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,4}),(false,{1,4}),(false,{3,5}),(true,{2,3}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,4}),(false,{1,4}),(false,{2,5}),(false,{3,5}),(true,{2,3})}, Witness.triplet {0,2,3})
]
lemma cert25_cover : (colorSets (tileVec 7)).image (fun rest => baseVec 2 ∪ rest) ⊆ (cert25.map Prod.fst).toFinset := by decide
lemma cert25_valid : cert25.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert25_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 7)).image (fun rest => baseVec 2 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert25 (cert25_cover hG) cert25_valid

def cert34 : List (Finset Colored × Witness) := [
({(false,{0,1}),(false,{2,3}),(true,{0,5}),(true,{1,5}),(true,{2,4}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,5}),(true,{0,5}),(true,{1,5}),(true,{2,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{3,5}),(true,{0,5}),(true,{1,5}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,5}),(false,{3,5}),(true,{0,5}),(true,{1,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{2,3}),(true,{0,5}),(true,{2,4}),(true,{3,4})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{2,3}),(false,{2,5}),(true,{0,5}),(true,{2,4})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{2,3}),(false,{3,5}),(true,{0,5}),(true,{3,4})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{2,3}),(false,{2,5}),(false,{3,5}),(true,{0,5})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{1,4}),(false,{2,3}),(true,{1,5}),(true,{2,4}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,4}),(false,{2,3}),(false,{2,5}),(true,{1,5}),(true,{2,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,4}),(false,{2,3}),(false,{3,5}),(true,{1,5}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,4}),(false,{2,3}),(false,{2,5}),(false,{3,5}),(true,{1,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,4}),(false,{2,3}),(true,{2,4}),(true,{3,4})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,4}),(false,{2,3}),(false,{2,5}),(true,{2,4})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,4}),(false,{2,3}),(false,{3,5}),(true,{3,4})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,4}),(false,{2,3}),(false,{2,5}),(false,{3,5})}, Witness.iso ![5,4,2,1,3,0] ![5,3,2,4,1,0] 4)
]
lemma cert34_cover : (colorSets (tileVec 7)).image (fun rest => baseVec 3 ∪ rest) ⊆ (cert34.map Prod.fst).toFinset := by decide
lemma cert34_valid : cert34.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert34_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 7)).image (fun rest => baseVec 3 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert34 (cert34_cover hG) cert34_valid
end PubLean02
