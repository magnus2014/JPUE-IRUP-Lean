import PubLean04CertBase
namespace PubLean02
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def repBlue (k : Fin 5) : Graph := ((graphRep k).filter (fun a => a.1 = true)).image Prod.snd
def repRed (k : Fin 5) : Graph := ((graphRep k).filter (fun a => a.1 = false)).image Prod.snd
lemma rep_edges (k : Fin 5) : (repBlue k).card+(repRed k).card=6 ∧
  (∀ e∈repBlue k,e.card=2) ∧ (∀ e∈repRed k,e.card=2) := by fin_cases k <;> decide
lemma rep_obstructs (k : Fin 5) : ¬∃ T:E,T.card=3 ∧ Good (repBlue k) (repRed k) T := by
  unfold Good; fin_cases k <;> decide
lemma rep_color_counts (k : Fin 5) :
  (repBlue k).card = (![4,6,3,2,0] : Fin 5 → ℕ) k := by fin_cases k <;> decide
lemma rep_colors_distinct (k l : Fin 5) (h : (repBlue k).card = (repBlue l).card) : k=l := by
  fin_cases k <;> fin_cases l <;> simp [rep_color_counts] at h ⊢
lemma rep_balanced_kernel (k : Fin 5) : PubLean03.BalancedKernelZero (repBlue k) (repRed k) := by
  intro z hz hker
  have ht : z 0 + z 1 + z 2 + z 3 + z 4 + z 5 = 0 := by
    simpa [PubLean03.mass,Fin.sum_univ_succ,add_assoc] using hz
  fin_cases k
  ·
    have h0 := hker ({0,1}:E) (by decide)
    have h0' : z 0 + z 1 = 0 := by simpa [PubLean03.mass] using h0
    have h1 := hker ({0,2}:E) (by decide)
    have h1' : z 0 + z 2 = 0 := by simpa [PubLean03.mass] using h1
    have h2 := hker ({0,3}:E) (by decide)
    have h2' : z 0 + z 3 = 0 := by simpa [PubLean03.mass] using h2
    have h3 := hker ({4,5}:E) (by decide)
    have h3' : z 4 + z 5 = 0 := by simpa [PubLean03.mass] using h3
    have h4 := hker ({0,4}:E) (by decide)
    have h4' : z 0 + z 4 = 0 := by simpa [PubLean03.mass] using h4
    have h5 := hker ({0,5}:E) (by decide)
    have h5' : z 0 + z 5 = 0 := by simpa [PubLean03.mass] using h5
    funext j
    fin_cases j
    · change z 0 = 0; linarith
    · change z 1 = 0; linarith
    · change z 2 = 0; linarith
    · change z 3 = 0; linarith
    · change z 4 = 0; linarith
    · change z 5 = 0; linarith
  ·
    have h0 := hker ({0,1}:E) (by decide)
    have h0' : z 0 + z 1 = 0 := by simpa [PubLean03.mass] using h0
    have h1 := hker ({0,2}:E) (by decide)
    have h1' : z 0 + z 2 = 0 := by simpa [PubLean03.mass] using h1
    have h2 := hker ({1,2}:E) (by decide)
    have h2' : z 1 + z 2 = 0 := by simpa [PubLean03.mass] using h2
    have h3 := hker ({3,4}:E) (by decide)
    have h3' : z 3 + z 4 = 0 := by simpa [PubLean03.mass] using h3
    have h4 := hker ({3,5}:E) (by decide)
    have h4' : z 3 + z 5 = 0 := by simpa [PubLean03.mass] using h4
    have h5 := hker ({4,5}:E) (by decide)
    have h5' : z 4 + z 5 = 0 := by simpa [PubLean03.mass] using h5
    funext j
    fin_cases j
    · change z 0 = 0; linarith
    · change z 1 = 0; linarith
    · change z 2 = 0; linarith
    · change z 3 = 0; linarith
    · change z 4 = 0; linarith
    · change z 5 = 0; linarith
  ·
    have h0 := hker ({0,1}:E) (by decide)
    have h0' : z 0 + z 1 = 0 := by simpa [PubLean03.mass] using h0
    have h1 := hker ({0,2}:E) (by decide)
    have h1' : z 0 + z 2 = 0 := by simpa [PubLean03.mass] using h1
    have h2 := hker ({3,4}:E) (by decide)
    have h2' : z 3 + z 4 = 0 := by simpa [PubLean03.mass] using h2
    have h3 := hker ({0,3}:E) (by decide)
    have h3' : z 0 + z 3 = 0 := by simpa [PubLean03.mass] using h3
    have h4 := hker ({0,4}:E) (by decide)
    have h4' : z 0 + z 4 = 0 := by simpa [PubLean03.mass] using h4
    have h5 := hker ({1,2}:E) (by decide)
    have h5' : z 1 + z 2 = 0 := by simpa [PubLean03.mass] using h5
    funext j
    fin_cases j
    · change z 0 = 0; linarith
    · change z 1 = 0; linarith
    · change z 2 = 0; linarith
    · change z 3 = 0; linarith
    · change z 4 = 0; linarith
    · change z 5 = 0; linarith
  ·
    have h0 := hker ({0,1}:E) (by decide)
    have h0' : z 0 + z 1 = 0 := by simpa [PubLean03.mass] using h0
    have h1 := hker ({0,2}:E) (by decide)
    have h1' : z 0 + z 2 = 0 := by simpa [PubLean03.mass] using h1
    have h2 := hker ({0,3}:E) (by decide)
    have h2' : z 0 + z 3 = 0 := by simpa [PubLean03.mass] using h2
    have h3 := hker ({0,4}:E) (by decide)
    have h3' : z 0 + z 4 = 0 := by simpa [PubLean03.mass] using h3
    have h4 := hker ({0,5}:E) (by decide)
    have h4' : z 0 + z 5 = 0 := by simpa [PubLean03.mass] using h4
    have h5 := hker ({1,2}:E) (by decide)
    have h5' : z 1 + z 2 = 0 := by simpa [PubLean03.mass] using h5
    funext j
    fin_cases j
    · change z 0 = 0; linarith
    · change z 1 = 0; linarith
    · change z 2 = 0; linarith
    · change z 3 = 0; linarith
    · change z 4 = 0; linarith
    · change z 5 = 0; linarith
  ·
    have h0 := hker ({0,1}:E) (by decide)
    have h0' : z 0 + z 1 = 0 := by simpa [PubLean03.mass] using h0
    have h1 := hker ({0,2}:E) (by decide)
    have h1' : z 0 + z 2 = 0 := by simpa [PubLean03.mass] using h1
    have h2 := hker ({1,2}:E) (by decide)
    have h2' : z 1 + z 2 = 0 := by simpa [PubLean03.mass] using h2
    have h3 := hker ({3,4}:E) (by decide)
    have h3' : z 3 + z 4 = 0 := by simpa [PubLean03.mass] using h3
    have h4 := hker ({3,5}:E) (by decide)
    have h4' : z 3 + z 5 = 0 := by simpa [PubLean03.mass] using h4
    have h5 := hker ({4,5}:E) (by decide)
    have h5' : z 4 + z 5 = 0 := by simpa [PubLean03.mass] using h5
    funext j
    fin_cases j
    · change z 0 = 0; linarith
    · change z 1 = 0; linarith
    · change z 2 = 0; linarith
    · change z 3 = 0; linarith
    · change z 4 = 0; linarith
    · change z 5 = 0; linarith
end PubLean02
#print axioms PubLean02.rep_obstructs
#print axioms PubLean02.rep_colors_distinct

#print axioms PubLean02.rep_balanced_kernel
