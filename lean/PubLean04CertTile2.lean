import PubLean04CertBase
namespace PubLean02
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def cert2 : List (Finset Colored × Witness) := [
({(true,{0,1}),(true,{0,2}),(true,{1,2}),(true,{2,3}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{2,4}),(true,{0,1}),(true,{0,2}),(true,{1,2}),(true,{2,3}),(true,{3,4})}, Witness.triplet {0,1,3}),
({(false,{2,5}),(true,{0,1}),(true,{0,2}),(true,{1,2}),(true,{2,3}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{2,4}),(false,{2,5}),(true,{0,1}),(true,{0,2}),(true,{1,2}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,3}),(true,{0,1}),(true,{0,2}),(true,{2,3}),(true,{3,4}),(true,{3,5})}, Witness.triplet {1,2,3}),
({(false,{0,3}),(false,{2,4}),(true,{0,1}),(true,{0,2}),(true,{2,3}),(true,{3,4})}, Witness.triplet {1,2,3}),
({(false,{0,3}),(false,{2,5}),(true,{0,1}),(true,{0,2}),(true,{2,3}),(true,{3,5})}, Witness.triplet {1,2,3}),
({(false,{0,3}),(false,{2,4}),(false,{2,5}),(true,{0,1}),(true,{0,2}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{1,3}),(true,{0,1}),(true,{1,2}),(true,{2,3}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{1,3}),(false,{2,4}),(true,{0,1}),(true,{1,2}),(true,{2,3}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{1,3}),(false,{2,5}),(true,{0,1}),(true,{1,2}),(true,{2,3}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{1,3}),(false,{2,4}),(false,{2,5}),(true,{0,1}),(true,{1,2}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,3}),(false,{1,3}),(true,{0,1}),(true,{2,3}),(true,{3,4}),(true,{3,5})}, Witness.iso ![5,4,3,0,2,1] ![3,5,4,2,1,0] 0),
({(false,{0,3}),(false,{1,3}),(false,{2,4}),(true,{0,1}),(true,{2,3}),(true,{3,4})}, Witness.iso ![4,3,2,0,1,5] ![3,4,2,1,0,5] 2),
({(false,{0,3}),(false,{1,3}),(false,{2,5}),(true,{0,1}),(true,{2,3}),(true,{3,5})}, Witness.iso ![4,3,2,0,5,1] ![3,5,2,1,0,4] 2),
({(false,{0,3}),(false,{1,3}),(false,{2,4}),(false,{2,5}),(true,{0,1}),(true,{2,3})}, Witness.triplet {0,1,2})
]
lemma cert2_cover : (colorSets (tileVec 2)).image (fun rest => baseVec 0 ∪ rest) ⊆ (cert2.map Prod.fst).toFinset := by decide
lemma cert2_valid : cert2.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert2_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 2)).image (fun rest => baseVec 0 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert2 (cert2_cover hG) cert2_valid

def cert11 : List (Finset Colored × Witness) := [
({(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{1,2}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{2,3}),(false,{2,4}),(true,{0,1}),(true,{0,2}),(true,{1,2}),(true,{3,4})}, Witness.triplet {0,1,3}),
({(false,{2,3}),(false,{2,5}),(true,{0,1}),(true,{0,2}),(true,{1,2}),(true,{3,5})}, Witness.triplet {0,1,3}),
({(false,{2,3}),(false,{2,4}),(false,{2,5}),(true,{0,1}),(true,{0,2}),(true,{1,2})}, Witness.triplet {0,1,2}),
({(false,{0,3}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,3}),(false,{2,3}),(false,{2,4}),(true,{0,1}),(true,{0,2}),(true,{3,4})}, Witness.triplet {0,1,4}),
({(false,{0,3}),(false,{2,3}),(false,{2,5}),(true,{0,1}),(true,{0,2}),(true,{3,5})}, Witness.triplet {0,1,5}),
({(false,{0,3}),(false,{2,3}),(false,{2,4}),(false,{2,5}),(true,{0,1}),(true,{0,2})}, Witness.triplet {0,1,2}),
({(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{1,2}),(true,{3,4}),(true,{3,5})}, Witness.triplet {1,4,5}),
({(false,{1,3}),(false,{2,3}),(false,{2,4}),(true,{0,1}),(true,{1,2}),(true,{3,4})}, Witness.triplet {0,1,4}),
({(false,{1,3}),(false,{2,3}),(false,{2,5}),(true,{0,1}),(true,{1,2}),(true,{3,5})}, Witness.triplet {0,1,5}),
({(false,{1,3}),(false,{2,3}),(false,{2,4}),(false,{2,5}),(true,{0,1}),(true,{1,2})}, Witness.triplet {0,1,2}),
({(false,{0,3}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,3}),(false,{1,3}),(false,{2,3}),(false,{2,4}),(true,{0,1}),(true,{3,4})}, Witness.triplet {0,1,4}),
({(false,{0,3}),(false,{1,3}),(false,{2,3}),(false,{2,5}),(true,{0,1}),(true,{3,5})}, Witness.triplet {0,1,5}),
({(false,{0,3}),(false,{1,3}),(false,{2,3}),(false,{2,4}),(false,{2,5}),(true,{0,1})}, Witness.triplet {0,1,2})
]
lemma cert11_cover : (colorSets (tileVec 2)).image (fun rest => baseVec 1 ∪ rest) ⊆ (cert11.map Prod.fst).toFinset := by decide
lemma cert11_valid : cert11.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert11_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 2)).image (fun rest => baseVec 1 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert11 (cert11_cover hG) cert11_valid

def cert20 : List (Finset Colored × Witness) := [
({(false,{0,1}),(true,{0,2}),(true,{1,2}),(true,{2,3}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,4}),(true,{0,2}),(true,{1,2}),(true,{2,3}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,5}),(true,{0,2}),(true,{1,2}),(true,{2,3}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{2,4}),(false,{2,5}),(true,{0,2}),(true,{1,2}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,3}),(true,{0,2}),(true,{2,3}),(true,{3,4}),(true,{3,5})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,3}),(false,{2,4}),(true,{0,2}),(true,{2,3}),(true,{3,4})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,3}),(false,{2,5}),(true,{0,2}),(true,{2,3}),(true,{3,5})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,3}),(false,{2,4}),(false,{2,5}),(true,{0,2}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{1,3}),(true,{1,2}),(true,{2,3}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,3}),(false,{2,4}),(true,{1,2}),(true,{2,3}),(true,{3,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,3}),(false,{2,5}),(true,{1,2}),(true,{2,3}),(true,{3,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,3}),(false,{2,4}),(false,{2,5}),(true,{1,2}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,3}),(false,{1,3}),(true,{2,3}),(true,{3,4}),(true,{3,5})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,3}),(false,{1,3}),(false,{2,4}),(true,{2,3}),(true,{3,4})}, Witness.triplet {2,3,5}),
({(false,{0,1}),(false,{0,3}),(false,{1,3}),(false,{2,5}),(true,{2,3}),(true,{3,5})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,3}),(false,{1,3}),(false,{2,4}),(false,{2,5}),(true,{2,3})}, Witness.triplet {3,4,5})
]
lemma cert20_cover : (colorSets (tileVec 2)).image (fun rest => baseVec 2 ∪ rest) ⊆ (cert20.map Prod.fst).toFinset := by decide
lemma cert20_valid : cert20.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert20_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 2)).image (fun rest => baseVec 2 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert20 (cert20_cover hG) cert20_valid

def cert29 : List (Finset Colored × Witness) := [
({(false,{0,1}),(false,{2,3}),(true,{0,2}),(true,{1,2}),(true,{3,4}),(true,{3,5})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{2,4}),(true,{0,2}),(true,{1,2}),(true,{3,4})}, Witness.iso ![2,1,0,4,3,5] ![2,1,0,4,3,5] 2),
({(false,{0,1}),(false,{2,3}),(false,{2,5}),(true,{0,2}),(true,{1,2}),(true,{3,5})}, Witness.iso ![2,1,0,4,5,3] ![2,1,0,5,3,4] 2),
({(false,{0,1}),(false,{2,3}),(false,{2,4}),(false,{2,5}),(true,{0,2}),(true,{1,2})}, Witness.iso ![2,1,0,5,4,3] ![2,1,0,5,4,3] 3),
({(false,{0,1}),(false,{0,3}),(false,{2,3}),(true,{0,2}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{2,3}),(false,{2,4}),(true,{0,2}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{2,3}),(false,{2,5}),(true,{0,2}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{2,3}),(false,{2,4}),(false,{2,5}),(true,{0,2})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,3}),(false,{2,3}),(true,{1,2}),(true,{3,4}),(true,{3,5})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{1,3}),(false,{2,3}),(false,{2,4}),(true,{1,2}),(true,{3,4})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{1,3}),(false,{2,3}),(false,{2,5}),(true,{1,2}),(true,{3,5})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{1,3}),(false,{2,3}),(false,{2,4}),(false,{2,5}),(true,{1,2})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{1,3}),(false,{2,3}),(true,{3,4}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{1,3}),(false,{2,3}),(false,{2,4}),(true,{3,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{1,3}),(false,{2,3}),(false,{2,5}),(true,{3,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{1,3}),(false,{2,3}),(false,{2,4}),(false,{2,5})}, Witness.triplet {0,4,5})
]
lemma cert29_cover : (colorSets (tileVec 2)).image (fun rest => baseVec 3 ∪ rest) ⊆ (cert29.map Prod.fst).toFinset := by decide
lemma cert29_valid : cert29.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert29_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 2)).image (fun rest => baseVec 3 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert29 (cert29_cover hG) cert29_valid
end PubLean02
