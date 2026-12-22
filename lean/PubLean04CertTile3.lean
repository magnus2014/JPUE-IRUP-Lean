import PubLean04CertBase
namespace PubLean02
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def cert3 : List (Finset Colored × Witness) := [
({(true,{0,1}),(true,{0,3}),(true,{1,3}),(true,{2,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{3,4}),(true,{0,1}),(true,{0,3}),(true,{1,3}),(true,{2,3}),(true,{2,4})}, Witness.triplet {0,1,2}),
({(false,{3,5}),(true,{0,1}),(true,{0,3}),(true,{1,3}),(true,{2,3}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{0,3}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(true,{0,1}),(true,{0,3}),(true,{2,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {1,2,3}),
({(false,{0,2}),(false,{3,4}),(true,{0,1}),(true,{0,3}),(true,{2,3}),(true,{2,4})}, Witness.triplet {1,2,3}),
({(false,{0,2}),(false,{3,5}),(true,{0,1}),(true,{0,3}),(true,{2,3}),(true,{2,5})}, Witness.triplet {1,2,3}),
({(false,{0,2}),(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{0,3}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{1,2}),(true,{0,1}),(true,{1,3}),(true,{2,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,2,3}),
({(false,{1,2}),(false,{3,4}),(true,{0,1}),(true,{1,3}),(true,{2,3}),(true,{2,4})}, Witness.triplet {0,2,3}),
({(false,{1,2}),(false,{3,5}),(true,{0,1}),(true,{1,3}),(true,{2,3}),(true,{2,5})}, Witness.triplet {0,2,3}),
({(false,{1,2}),(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{0,2}),(false,{1,2}),(true,{0,1}),(true,{2,3}),(true,{2,4}),(true,{2,5})}, Witness.iso ![5,4,0,3,2,1] ![2,5,4,3,1,0] 0),
({(false,{0,2}),(false,{1,2}),(false,{3,4}),(true,{0,1}),(true,{2,3}),(true,{2,4})}, Witness.iso ![4,3,0,2,1,5] ![2,4,3,1,0,5] 2),
({(false,{0,2}),(false,{1,2}),(false,{3,5}),(true,{0,1}),(true,{2,3}),(true,{2,5})}, Witness.iso ![4,3,0,2,5,1] ![2,5,3,1,0,4] 2),
({(false,{0,2}),(false,{1,2}),(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{2,3})}, Witness.triplet {0,1,3})
]
lemma cert3_cover : (colorSets (tileVec 3)).image (fun rest => baseVec 0 ∪ rest) ⊆ (cert3.map Prod.fst).toFinset := by decide
lemma cert3_valid : cert3.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert3_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 3)).image (fun rest => baseVec 0 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert3 (cert3_cover hG) cert3_valid

def cert12 : List (Finset Colored × Witness) := [
({(false,{2,3}),(true,{0,1}),(true,{0,3}),(true,{1,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{2,3}),(false,{3,4}),(true,{0,1}),(true,{0,3}),(true,{1,3}),(true,{2,4})}, Witness.triplet {0,1,2}),
({(false,{2,3}),(false,{3,5}),(true,{0,1}),(true,{0,3}),(true,{1,3}),(true,{2,5})}, Witness.triplet {0,1,2}),
({(false,{2,3}),(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{0,3}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{2,3}),(true,{0,1}),(true,{0,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,4,5}),
({(false,{0,2}),(false,{2,3}),(false,{3,4}),(true,{0,1}),(true,{0,3}),(true,{2,4})}, Witness.triplet {0,1,4}),
({(false,{0,2}),(false,{2,3}),(false,{3,5}),(true,{0,1}),(true,{0,3}),(true,{2,5})}, Witness.triplet {0,1,5}),
({(false,{0,2}),(false,{2,3}),(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{0,3})}, Witness.triplet {0,1,3}),
({(false,{1,2}),(false,{2,3}),(true,{0,1}),(true,{1,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {1,4,5}),
({(false,{1,2}),(false,{2,3}),(false,{3,4}),(true,{0,1}),(true,{1,3}),(true,{2,4})}, Witness.triplet {0,1,4}),
({(false,{1,2}),(false,{2,3}),(false,{3,5}),(true,{0,1}),(true,{1,3}),(true,{2,5})}, Witness.triplet {0,1,5}),
({(false,{1,2}),(false,{2,3}),(false,{3,4}),(false,{3,5}),(true,{0,1}),(true,{1,3})}, Witness.triplet {0,1,3}),
({(false,{0,2}),(false,{1,2}),(false,{2,3}),(true,{0,1}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,4,5}),
({(false,{0,2}),(false,{1,2}),(false,{2,3}),(false,{3,4}),(true,{0,1}),(true,{2,4})}, Witness.triplet {0,1,4}),
({(false,{0,2}),(false,{1,2}),(false,{2,3}),(false,{3,5}),(true,{0,1}),(true,{2,5})}, Witness.triplet {0,1,5}),
({(false,{0,2}),(false,{1,2}),(false,{2,3}),(false,{3,4}),(false,{3,5}),(true,{0,1})}, Witness.triplet {0,1,3})
]
lemma cert12_cover : (colorSets (tileVec 3)).image (fun rest => baseVec 1 ∪ rest) ⊆ (cert12.map Prod.fst).toFinset := by decide
lemma cert12_valid : cert12.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert12_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 3)).image (fun rest => baseVec 1 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert12 (cert12_cover hG) cert12_valid

def cert21 : List (Finset Colored × Witness) := [
({(false,{0,1}),(true,{0,3}),(true,{1,3}),(true,{2,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{3,4}),(true,{0,3}),(true,{1,3}),(true,{2,3}),(true,{2,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{3,5}),(true,{0,3}),(true,{1,3}),(true,{2,3}),(true,{2,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{3,4}),(false,{3,5}),(true,{0,3}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,2}),(true,{0,3}),(true,{2,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,2}),(false,{3,4}),(true,{0,3}),(true,{2,3}),(true,{2,4})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,2}),(false,{3,5}),(true,{0,3}),(true,{2,3}),(true,{2,5})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,2}),(false,{3,4}),(false,{3,5}),(true,{0,3}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{1,2}),(true,{1,3}),(true,{2,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,2}),(false,{3,4}),(true,{1,3}),(true,{2,3}),(true,{2,4})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,2}),(false,{3,5}),(true,{1,3}),(true,{2,3}),(true,{2,5})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,2}),(false,{3,4}),(false,{3,5}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,2}),(false,{1,2}),(true,{2,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,2}),(false,{1,2}),(false,{3,4}),(true,{2,3}),(true,{2,4})}, Witness.triplet {2,3,5}),
({(false,{0,1}),(false,{0,2}),(false,{1,2}),(false,{3,5}),(true,{2,3}),(true,{2,5})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,2}),(false,{1,2}),(false,{3,4}),(false,{3,5}),(true,{2,3})}, Witness.triplet {2,4,5})
]
lemma cert21_cover : (colorSets (tileVec 3)).image (fun rest => baseVec 2 ∪ rest) ⊆ (cert21.map Prod.fst).toFinset := by decide
lemma cert21_valid : cert21.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert21_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 3)).image (fun rest => baseVec 2 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert21 (cert21_cover hG) cert21_valid

def cert30 : List (Finset Colored × Witness) := [
({(false,{0,1}),(false,{2,3}),(true,{0,3}),(true,{1,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{2,3}),(false,{3,4}),(true,{0,3}),(true,{1,3}),(true,{2,4})}, Witness.iso ![2,1,4,0,3,5] ![3,1,0,4,2,5] 2),
({(false,{0,1}),(false,{2,3}),(false,{3,5}),(true,{0,3}),(true,{1,3}),(true,{2,5})}, Witness.iso ![2,1,4,0,5,3] ![3,1,0,5,2,4] 2),
({(false,{0,1}),(false,{2,3}),(false,{3,4}),(false,{3,5}),(true,{0,3}),(true,{1,3})}, Witness.iso ![2,1,5,0,4,3] ![3,1,0,5,4,2] 3),
({(false,{0,1}),(false,{0,2}),(false,{2,3}),(true,{0,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{2,3}),(false,{3,4}),(true,{0,3}),(true,{2,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{2,3}),(false,{3,5}),(true,{0,3}),(true,{2,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{2,3}),(false,{3,4}),(false,{3,5}),(true,{0,3})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,2}),(false,{2,3}),(true,{1,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{1,2}),(false,{2,3}),(false,{3,4}),(true,{1,3}),(true,{2,4})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{1,2}),(false,{2,3}),(false,{3,5}),(true,{1,3}),(true,{2,5})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{1,2}),(false,{2,3}),(false,{3,4}),(false,{3,5}),(true,{1,3})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{1,2}),(false,{2,3}),(true,{2,4}),(true,{2,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{1,2}),(false,{2,3}),(false,{3,4}),(true,{2,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{1,2}),(false,{2,3}),(false,{3,5}),(true,{2,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{1,2}),(false,{2,3}),(false,{3,4}),(false,{3,5})}, Witness.triplet {0,4,5})
]
lemma cert30_cover : (colorSets (tileVec 3)).image (fun rest => baseVec 3 ∪ rest) ⊆ (cert30.map Prod.fst).toFinset := by decide
lemma cert30_valid : cert30.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert30_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 3)).image (fun rest => baseVec 3 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert30 (cert30_cover hG) cert30_valid
end PubLean02
