import PubLean04CertBase
namespace PubLean02
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def cert4 : List (Finset Colored × Witness) := [
({(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,2}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{0,3}),(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{0,3}),(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{2,3})}, Witness.iso ![0,3,5,4,2,1] ![0,5,4,1,3,2] 0),
({(false,{1,4}),(true,{0,1}),(true,{0,4}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{1,4}),(true,{0,1}),(true,{0,4}),(true,{1,2}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{0,3}),(false,{1,4}),(true,{0,1}),(true,{0,4}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{0,3}),(false,{1,4}),(true,{0,1}),(true,{0,4}),(true,{2,3})}, Witness.iso ![0,2,4,3,1,5] ![0,4,1,3,2,5] 2),
({(false,{1,5}),(true,{0,1}),(true,{0,5}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{1,5}),(true,{0,1}),(true,{0,5}),(true,{1,2}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{0,3}),(false,{1,5}),(true,{0,1}),(true,{0,5}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{0,3}),(false,{1,5}),(true,{0,1}),(true,{0,5}),(true,{2,3})}, Witness.iso ![0,2,4,3,5,1] ![0,5,1,3,2,4] 2),
({(false,{1,4}),(false,{1,5}),(true,{0,1}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{1,4}),(false,{1,5}),(true,{0,1}),(true,{1,2}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{0,3}),(false,{1,4}),(false,{1,5}),(true,{0,1}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{0,3}),(false,{1,4}),(false,{1,5}),(true,{0,1}),(true,{2,3})}, Witness.triplet {1,2,3})
]
lemma cert4_cover : (colorSets (tileVec 4)).image (fun rest => baseVec 0 ∪ rest) ⊆ (cert4.map Prod.fst).toFinset := by decide
lemma cert4_valid : cert4.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert4_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 4)).image (fun rest => baseVec 0 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert4 (cert4_cover hG) cert4_valid

def cert13 : List (Finset Colored × Witness) := [
({(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,2}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,2})}, Witness.triplet {0,1,3}),
({(false,{0,3}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{0,3}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{0,5})}, Witness.triplet {0,1,4}),
({(false,{1,4}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{1,2}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{1,4}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{1,2})}, Witness.triplet {0,1,3}),
({(false,{0,3}),(false,{1,4}),(false,{2,3}),(true,{0,1}),(true,{0,4}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{0,3}),(false,{1,4}),(false,{2,3}),(true,{0,1}),(true,{0,4})}, Witness.triplet {0,1,5}),
({(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{0,5}),(true,{1,2}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{0,5}),(true,{1,2})}, Witness.triplet {0,1,3}),
({(false,{0,3}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{0,5}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{0,3}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{0,5})}, Witness.triplet {0,1,4}),
({(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{1,2}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{1,2})}, Witness.triplet {0,1,3}),
({(false,{0,3}),(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{0,1}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{0,3}),(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{0,1})}, Witness.triplet {0,4,5})
]
lemma cert13_cover : (colorSets (tileVec 4)).image (fun rest => baseVec 1 ∪ rest) ⊆ (cert13.map Prod.fst).toFinset := by decide
lemma cert13_valid : cert13.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert13_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 4)).image (fun rest => baseVec 1 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert13 (cert13_cover hG) cert13_valid

def cert22 : List (Finset Colored × Witness) := [
({(false,{0,1}),(true,{0,4}),(true,{0,5}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,2}),(true,{0,4}),(true,{0,5}),(true,{1,2}),(true,{2,3})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,3}),(true,{0,4}),(true,{0,5}),(true,{1,3}),(true,{2,3})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(true,{0,4}),(true,{0,5}),(true,{2,3})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{1,4}),(true,{0,4}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,2}),(false,{1,4}),(true,{0,4}),(true,{1,2}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,3}),(false,{1,4}),(true,{0,4}),(true,{1,3}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{1,4}),(true,{0,4}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{1,5}),(true,{0,5}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,2}),(false,{1,5}),(true,{0,5}),(true,{1,2}),(true,{2,3})}, Witness.triplet {2,3,5}),
({(false,{0,1}),(false,{0,3}),(false,{1,5}),(true,{0,5}),(true,{1,3}),(true,{2,3})}, Witness.triplet {2,3,5}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{1,5}),(true,{0,5}),(true,{2,3})}, Witness.triplet {2,3,5}),
({(false,{0,1}),(false,{1,4}),(false,{1,5}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,2}),(false,{1,4}),(false,{1,5}),(true,{1,2}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,3}),(false,{1,4}),(false,{1,5}),(true,{1,3}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{1,4}),(false,{1,5}),(true,{2,3})}, Witness.triplet {1,2,3})
]
lemma cert22_cover : (colorSets (tileVec 4)).image (fun rest => baseVec 2 ∪ rest) ⊆ (cert22.map Prod.fst).toFinset := by decide
lemma cert22_valid : cert22.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert22_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 4)).image (fun rest => baseVec 2 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert22 (cert22_cover hG) cert22_valid

def cert31 : List (Finset Colored × Witness) := [
({(false,{0,1}),(false,{2,3}),(true,{0,4}),(true,{0,5}),(true,{1,2}),(true,{1,3})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{2,3}),(true,{0,4}),(true,{0,5}),(true,{1,2})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{2,3}),(true,{0,4}),(true,{0,5}),(true,{1,3})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{2,3}),(true,{0,4}),(true,{0,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,4}),(false,{2,3}),(true,{0,4}),(true,{1,2}),(true,{1,3})}, Witness.iso ![4,0,2,1,3,5] ![1,3,2,4,0,5] 2),
({(false,{0,1}),(false,{0,2}),(false,{1,4}),(false,{2,3}),(true,{0,4}),(true,{1,2})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{1,4}),(false,{2,3}),(true,{0,4}),(true,{1,3})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{1,4}),(false,{2,3}),(true,{0,4})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,5}),(false,{2,3}),(true,{0,5}),(true,{1,2}),(true,{1,3})}, Witness.iso ![4,0,2,1,5,3] ![1,3,2,5,0,4] 2),
({(false,{0,1}),(false,{0,2}),(false,{1,5}),(false,{2,3}),(true,{0,5}),(true,{1,2})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{1,5}),(false,{2,3}),(true,{0,5}),(true,{1,3})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{1,5}),(false,{2,3}),(true,{0,5})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{1,2}),(true,{1,3})}, Witness.iso ![5,0,2,1,4,3] ![1,3,2,5,4,0] 3),
({(false,{0,1}),(false,{0,2}),(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{1,2})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{1,4}),(false,{1,5}),(false,{2,3}),(true,{1,3})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{1,4}),(false,{1,5}),(false,{2,3})}, Witness.triplet {0,4,5})
]
lemma cert31_cover : (colorSets (tileVec 4)).image (fun rest => baseVec 3 ∪ rest) ⊆ (cert31.map Prod.fst).toFinset := by decide
lemma cert31_valid : cert31.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert31_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 4)).image (fun rest => baseVec 3 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert31 (cert31_cover hG) cert31_valid
end PubLean02
