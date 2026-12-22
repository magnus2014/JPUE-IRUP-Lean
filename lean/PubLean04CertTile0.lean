import PubLean04CertBase
namespace PubLean02
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def cert0 : List (Finset Colored × Witness) := [
({(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,2}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{0,3}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{0,3}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{1,2}),(true,{0,1}),(true,{0,2}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{0,2}),(false,{1,2}),(true,{0,1}),(true,{0,2}),(true,{1,2}),(true,{2,3})}, Witness.triplet {0,1,3}),
({(false,{0,3}),(false,{1,2}),(true,{0,1}),(true,{0,2}),(true,{1,3}),(true,{2,3})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{0,2}),(false,{0,3}),(false,{1,2}),(true,{0,1}),(true,{0,2}),(true,{2,3})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{1,3}),(true,{0,1}),(true,{0,3}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{1,3}),(true,{0,1}),(true,{0,3}),(true,{1,2}),(true,{2,3})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{0,3}),(false,{1,3}),(true,{0,1}),(true,{0,3}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{0,3}),(false,{1,3}),(true,{0,1}),(true,{0,3}),(true,{2,3})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{1,2}),(false,{1,3}),(true,{0,1}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,2}),(false,{1,2}),(false,{1,3}),(true,{0,1}),(true,{1,2}),(true,{2,3})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{0,3}),(false,{1,2}),(false,{1,3}),(true,{0,1}),(true,{1,3}),(true,{2,3})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{0,2}),(false,{0,3}),(false,{1,2}),(false,{1,3}),(true,{0,1}),(true,{2,3})}, Witness.kernel ![0,0,0,0,-1,1] 4)
]
lemma cert0_cover : (colorSets (tileVec 0)).image (fun rest => baseVec 0 ∪ rest) ⊆ (cert0.map Prod.fst).toFinset := by decide
lemma cert0_valid : cert0.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert0_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 0)).image (fun rest => baseVec 0 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert0 (cert0_cover hG) cert0_valid

def cert9 : List (Finset Colored × Witness) := [
({(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,2}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,2})}, Witness.triplet {0,1,3}),
({(false,{0,3}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{0,3}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{0,3})}, Witness.triplet {0,1,4}),
({(false,{1,2}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{1,2}),(true,{1,3})}, Witness.triplet {0,1,3}),
({(false,{0,2}),(false,{1,2}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{1,2})}, Witness.triplet {0,1,3}),
({(false,{0,3}),(false,{1,2}),(false,{2,3}),(true,{0,1}),(true,{0,2}),(true,{1,3})}, Witness.triplet {0,1,4}),
({(false,{0,2}),(false,{0,3}),(false,{1,2}),(false,{2,3}),(true,{0,1}),(true,{0,2})}, Witness.triplet {0,1,4}),
({(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{0,3}),(true,{1,2}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{0,3}),(true,{1,2})}, Witness.triplet {0,1,4}),
({(false,{0,3}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{0,3}),(true,{1,3})}, Witness.triplet {0,1,2}),
({(false,{0,2}),(false,{0,3}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{0,3})}, Witness.triplet {0,1,4}),
({(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{1,2}),(true,{1,3})}, Witness.triplet {0,1,4}),
({(false,{0,2}),(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{1,2})}, Witness.triplet {0,1,4}),
({(false,{0,3}),(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{0,1}),(true,{1,3})}, Witness.triplet {0,1,4}),
({(false,{0,2}),(false,{0,3}),(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{0,1})}, Witness.triplet {0,1,4})
]
lemma cert9_cover : (colorSets (tileVec 0)).image (fun rest => baseVec 1 ∪ rest) ⊆ (cert9.map Prod.fst).toFinset := by decide
lemma cert9_valid : cert9.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert9_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 0)).image (fun rest => baseVec 1 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert9 (cert9_cover hG) cert9_valid

def cert18 : List (Finset Colored × Witness) := [
({(false,{0,1}),(true,{0,2}),(true,{0,3}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,2}),(true,{0,2}),(true,{0,3}),(true,{1,2}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,3}),(true,{0,2}),(true,{0,3}),(true,{1,3}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(true,{0,2}),(true,{0,3}),(true,{2,3})}, Witness.triplet {1,2,3}),
({(false,{0,1}),(false,{1,2}),(true,{0,2}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,2}),(false,{1,2}),(true,{0,2}),(true,{1,2}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,3}),(false,{1,2}),(true,{0,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{1,2}),(true,{0,2}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{1,3}),(true,{0,3}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,2}),(false,{1,3}),(true,{0,3}),(true,{1,2}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,3}),(false,{1,3}),(true,{0,3}),(true,{1,3}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{1,3}),(true,{0,3}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{1,2}),(false,{1,3}),(true,{1,2}),(true,{1,3}),(true,{2,3})}, Witness.triplet {0,2,3}),
({(false,{0,1}),(false,{0,2}),(false,{1,2}),(false,{1,3}),(true,{1,2}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,3}),(false,{1,2}),(false,{1,3}),(true,{1,3}),(true,{2,3})}, Witness.triplet {2,3,4}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{1,2}),(false,{1,3}),(true,{2,3})}, Witness.triplet {2,3,4})
]
lemma cert18_cover : (colorSets (tileVec 0)).image (fun rest => baseVec 2 ∪ rest) ⊆ (cert18.map Prod.fst).toFinset := by decide
lemma cert18_valid : cert18.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert18_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 0)).image (fun rest => baseVec 2 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert18 (cert18_cover hG) cert18_valid

def cert27 : List (Finset Colored × Witness) := [
({(false,{0,1}),(false,{2,3}),(true,{0,2}),(true,{0,3}),(true,{1,2}),(true,{1,3})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{0,1}),(false,{0,2}),(false,{2,3}),(true,{0,2}),(true,{0,3}),(true,{1,2})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{0,1}),(false,{0,3}),(false,{2,3}),(true,{0,2}),(true,{0,3}),(true,{1,3})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{2,3}),(true,{0,2}),(true,{0,3})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,2}),(false,{2,3}),(true,{0,2}),(true,{1,2}),(true,{1,3})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{0,1}),(false,{0,2}),(false,{1,2}),(false,{2,3}),(true,{0,2}),(true,{1,2})}, Witness.triplet {2,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{1,2}),(false,{2,3}),(true,{0,2}),(true,{1,3})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{1,2}),(false,{2,3}),(true,{0,2})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,3}),(false,{2,3}),(true,{0,3}),(true,{1,2}),(true,{1,3})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{0,1}),(false,{0,2}),(false,{1,3}),(false,{2,3}),(true,{0,3}),(true,{1,2})}, Witness.kernel ![0,0,0,0,-1,1] 4),
({(false,{0,1}),(false,{0,3}),(false,{1,3}),(false,{2,3}),(true,{0,3}),(true,{1,3})}, Witness.triplet {3,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{1,3}),(false,{2,3}),(true,{0,3})}, Witness.triplet {0,4,5}),
({(false,{0,1}),(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{1,2}),(true,{1,3})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{1,2})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,3}),(false,{1,2}),(false,{1,3}),(false,{2,3}),(true,{1,3})}, Witness.triplet {1,4,5}),
({(false,{0,1}),(false,{0,2}),(false,{0,3}),(false,{1,2}),(false,{1,3}),(false,{2,3})}, Witness.triplet {0,4,5})
]
lemma cert27_cover : (colorSets (tileVec 0)).image (fun rest => baseVec 3 ∪ rest) ⊆ (cert27.map Prod.fst).toFinset := by decide
lemma cert27_valid : cert27.all (fun p => decide (Valid p.1 p.2)) = true := by decide
lemma cert27_exists (G : Finset Colored) (hG : G ∈ (colorSets (tileVec 0)).image (fun rest => baseVec 3 ∪ rest)) : ∃ w, Valid G w :=
  cover_of_list G cert27 (cert27_cover hG) cert27_valid
end PubLean02
