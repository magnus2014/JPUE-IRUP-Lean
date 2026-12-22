import PubLean04CertBase
namespace PubLean02
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def cert1 : List (Finset Colored × Witness) := [
({(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,4}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{0,5}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{1,2}),(true,{0,1}),(true,{0,2}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{0,4}),(false,{1,2}),(true,{0,1}),(true,{0,2}),(true,{1,4}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{0,5}),(false,{1,2}),(true,{0,1}),(true,{0,2}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{0,4}),(false,{0,5}),(false,{1,2}),(true,{0,1}),(true,{0,2}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{1,3}),(true,{0,1}),(true,{0,3}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{1,3}),(true,{0,1}),(true,{0,3}),(true,{1,4}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{1,3}),(true,{0,1}),(true,{0,3}),(true,{1,5}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{0,5}),(false,{1,3}),(true,{0,1}),(true,{0,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{1,2}),(false,{1,3}),(true,{0,1}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.iso ![3,0,5,4,2,1] ![1,5,4,0,3,2] 0),
({(false,{0,4}),(false,{1,2}),(false,{1,3}),(true,{0,1}),(true,{1,4}),(true,{2,3})}, Witness.iso ![2,0,4,3,1,5] ![1,4,0,3,2,5] 2),
({(false,{0,5}),(false,{1,2}),(false,{1,3}),(true,{0,1}),(true,{1,5}),(true,{2,3})}, Witness.iso ![2,0,4,3,5,1] ![1,5,0,3,2,4] 2),
({(false,{0,4}),(false,{0,5}),(false,{1,2}),(false,{1,3}),(true,{0,1}),(true,{2,3})}, Witness.triplet {0,2,3})
]
lemma cert1_cover : (colorSets (tileVec 1)).image (fun rest => baseVec 0 ∪ rest) ⊆ (cert1.map Prod.fst).toFinset := by decide
lemma cert1_valid : cert1.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert1_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 1)).image (fun rest => baseVec 0 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert1 (cert1_cover hG) cert1_valid

def cert10 : List (Finset Colored × Witness) := [
({(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,4})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{0,5}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{0,3})}, Witness.triplet {0,1,2}),
({(false,{1,2}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,1,3}),
({(false,{0,4}),(false,{1,2}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{1,4})}, Witness.triplet {0,1,3}),
({(false,{0,5}),(false,{1,2}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{1,5})}, Witness.triplet {0,1,3}),
({(false,{0,4}),(false,{0,5}),(false,{1,2}),(false,{2,3}),(true,{0,1}),(true,{0,2})}, Witness.triplet {0,1,3}),
({(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{0,3}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{0,3}),(true,{1,4})}, Witness.triplet {0,1,2}),
({(false,{0,5}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{0,3}),(true,{1,5})}, Witness.triplet {0,1,2}),
({(false,{0,4}),(false,{0,5}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{0,3})}, Witness.triplet {0,1,2}),
({(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,1,4}),
({(false,{0,4}),(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{1,4})}, Witness.triplet {0,1,5}),
({(false,{0,5}),(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{1,5})}, Witness.triplet {0,1,4}),
({(false,{0,4}),(false,{0,5}),(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{0,1})}, Witness.triplet {1,4,5})
]
lemma cert10_cover : (colorSets (tileVec 1)).image (fun rest => baseVec 1 ∪ rest) ⊆ (cert10.map Prod.fst).toFinset := by decide
lemma cert10_valid : cert10.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert10_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 1)).image (fun rest => baseVec 1 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert10 (cert10_cover hG) cert10_valid

def cert19 : List (Finset Colored × Witness) := [
({(false,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,4}),(true,{0,2}),(true,{0,3}),(true,{1,4}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,5}),(true,{0,2}),(true,{0,3}),(true,{1,5}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(true,{0,2}),(true,{0,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,2}),(true,{0,2}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,2}),(true,{0,2}),(true,{1,4}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,5}),(false,{1,2}),(true,{0,2}),(true,{1,5}),(true,{2,3})}, Witness.triplet {2,3,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{1,2}),(true,{0,2}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,3}),(true,{0,3}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,3}),(true,{0,3}),(true,{1,4}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,5}),(false,{1,3}),(true,{0,3}),(true,{1,5}),(true,{2,3})}, Witness.triplet {2,3,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{1,3}),(true,{0,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{1,2}),(false,{1,3}),(true,{1,4}),(true,{1,5}),(true,{2,3})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,2}),(false,{1,3}),(true,{1,4}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,5}),(false,{1,2}),(false,{1,3}),(true,{1,5}),(true,{2,3})}, Witness.triplet {2,3,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{1,2}),(false,{1,3}),(true,{2,3})}, Witness.triplet {0,2,3})
]
lemma cert19_cover : (colorSets (tileVec 1)).image (fun rest => baseVec 2 ∪ rest) ⊆ (cert19.map Prod.fst).toFinset := by decide
lemma cert19_valid : cert19.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert19_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 1)).image (fun rest => baseVec 2 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert19 (cert19_cover hG) cert19_valid

def cert28 : List (Finset Colored × Witness) := [
({(false,{0,1}),(false,{2,3}),(true,{0,2}),(true,{0,3}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{2,3}),(true,{0,2}),(true,{0,3}),(true,{1,4})}, Witness.iso ![0,4,2,1,3,5] ![0,3,2,4,1,5] 2),
({(false,{0,1}),(false,{0,5}),(false,{2,3}),(true,{0,2}),(true,{0,3}),(true,{1,5})}, Witness.iso ![0,4,2,1,5,3] ![0,3,2,5,1,4] 2),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{2,3}),(true,{0,2}),(true,{0,3})}, Witness.iso ![0,5,2,1,4,3] ![0,3,2,5,4,1] 3),
({(false,{0,1}),(false,{1,2}),(false,{2,3}),(true,{0,2}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,2}),(false,{2,3}),(true,{0,2}),(true,{1,4})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{1,2}),(false,{2,3}),(true,{0,2}),(true,{1,5})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{1,2}),(false,{2,3}),(true,{0,2})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{1,3}),(false,{2,3}),(true,{0,3}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,3}),(false,{2,3}),(true,{0,3}),(true,{1,4})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{1,3}),(false,{2,3}),(true,{0,3}),(true,{1,5})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{1,3}),(false,{2,3}),(true,{0,3})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{1,4}),(true,{1,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{1,4})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,5}),(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{1,5})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,4}),(false,{0,5}),(false,{1,2}),(false,{1,3}),(false,{2,3})}, Witness.triplet {1,4,5})
]
lemma cert28_cover : (colorSets (tileVec 1)).image (fun rest => baseVec 3 ∪ rest) ⊆ (cert28.map Prod.fst).toFinset := by decide
lemma cert28_valid : cert28.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert28_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 1)).image (fun rest => baseVec 3 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert28 (cert28_cover hG) cert28_valid
end PubLean02
