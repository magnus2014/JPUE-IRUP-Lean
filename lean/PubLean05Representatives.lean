import PubLean05Rationalize

namespace PubLean05
open Finset
open scoped BigOperators

def RepCertificate {n:ℕ} (A:Fin 6→Finset (Fin n)) (b:Fin 6→ℤ) (u:ℚ) (h:ℕ)
    (C:Finset (Finset (Fin n)×ℤ)) : Prop :=
  univ.image (fun r=>(A r,b r))=C ∧ Vertex A b (fun _=>u) ∧ RatOptimal A b (fun _=>u) ∧
  mass (fun _=>u : Fin n→ℚ) univ=h ∧
  (∀ T,CoverGood A b T→h+1≤T.card) ∧ ∃ T,CoverGood A b T ∧ T.card=h+1

lemma certify_rep {n:ℕ} (A:Fin 6→Finset (Fin n)) (b:Fin 6→ℤ) (u:ℚ) (h:ℕ)
    (C:Finset (Finset (Fin n)×ℤ)) (code:univ.image (fun r=>(A r,b r))=C)
    (hu:0<u ∧ u<1) (hle:h≤n) (tight:∀r,mass (fun _=>u) (A r)=b r)
    (rank:CoverKernel A) (cost:mass (fun _=>u : Fin n→ℚ) univ=h)
    (lower:∀ y:Fin n→ℚ,CoverFeasible A b y→(h:ℚ)≤mass y univ)
    (bad:¬∃ T:Finset (Fin n),T.card=h ∧ CoverGood A b T)
    (good:∃ T:Finset (Fin n),CoverGood A b T ∧ T.card=h+1) :
    RepCertificate A b u h C := by
  let x:Fin n→ℚ:=fun _=>u
  have box:Box x:=fun i=>⟨hu.1.le,hu.2.le⟩
  have feas:CoverFeasible A b x:=fun i=>(tight i).ge
  have red:Reduced A b x := by
    intro v hv
    apply rank v
    intro r
    exact hv.2 r (mem_filter.mpr ⟨mem_univ _,tight r⟩)
  have vert:=reduced_is_vertex A b x box feas red
  refine ⟨code,vert,⟨box,feas,?_⟩,cost,?_,good⟩
  · intro y _ hf
    exact cost.le.trans (lower y hf)
  · intro T hg
    by_contra hn
    have hc:T.card≤h:=by omega
    obtain ⟨U,hs,hu⟩:=complete_to_card T h hc hle
    exact bad ⟨U,hu,good_mono A b hs hg⟩

def repP4A : Fin 6→Finset (Fin 4) := ![{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]
def repP4B : Fin 6→ℤ := ![1,1,1,1,1,1]
theorem certificate_P4 : RepCertificate repP4A repP4B (1/2) 2 (P4Rows) := by
  apply certify_rep
  · decide
  · norm_num
  · decide
  · intro r
    fin_cases r
    · change mass (fun _ : Fin 4=>(1/2:ℚ)) ({0,1}:Finset (Fin 4))=1
      have hc : ({0,1}:Finset (Fin 4)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 4=>(1/2:ℚ)) ({0,2}:Finset (Fin 4))=1
      have hc : ({0,2}:Finset (Fin 4)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 4=>(1/2:ℚ)) ({0,3}:Finset (Fin 4))=1
      have hc : ({0,3}:Finset (Fin 4)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 4=>(1/2:ℚ)) ({1,2}:Finset (Fin 4))=1
      have hc : ({1,2}:Finset (Fin 4)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 4=>(1/2:ℚ)) ({1,3}:Finset (Fin 4))=1
      have hc : ({1,3}:Finset (Fin 4)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 4=>(1/2:ℚ)) ({2,3}:Finset (Fin 4))=1
      have hc : ({2,3}:Finset (Fin 4)).card=2 := by decide
      norm_num [mass,hc]
  · intro z hz
    have h0 := hz 0
    have h0' : z 0+z 1=0 := by
      change mass z ({0,1}:Finset (Fin 4))=0 at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : z 0+z 2=0 := by
      change mass z ({0,2}:Finset (Fin 4))=0 at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : z 0+z 3=0 := by
      change mass z ({0,3}:Finset (Fin 4))=0 at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : z 1+z 2=0 := by
      change mass z ({1,2}:Finset (Fin 4))=0 at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : z 1+z 3=0 := by
      change mass z ({1,3}:Finset (Fin 4))=0 at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : z 2+z 3=0 := by
      change mass z ({2,3}:Finset (Fin 4))=0 at h5
      simpa [mass,add_assoc] using h5
    funext j
    fin_cases j
    · change z 0=0; linarith
    · change z 1=0; linarith
    · change z 2=0; linarith
    · change z 3=0; linarith
  · norm_num [mass,Fin.sum_univ_succ]
  · intro z hz
    have h0 := hz 0
    have h0' : (1:ℚ)≤z 0+z 1 := by
      change (1:ℚ)≤mass z ({0,1}:Finset (Fin 4)) at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : (1:ℚ)≤z 0+z 2 := by
      change (1:ℚ)≤mass z ({0,2}:Finset (Fin 4)) at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : (1:ℚ)≤z 0+z 3 := by
      change (1:ℚ)≤mass z ({0,3}:Finset (Fin 4)) at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : (1:ℚ)≤z 1+z 2 := by
      change (1:ℚ)≤mass z ({1,2}:Finset (Fin 4)) at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : (1:ℚ)≤z 1+z 3 := by
      change (1:ℚ)≤mass z ({1,3}:Finset (Fin 4)) at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : (1:ℚ)≤z 2+z 3 := by
      change (1:ℚ)≤mass z ({2,3}:Finset (Fin 4)) at h5
      simpa [mass,add_assoc] using h5
    simp [mass,Fin.sum_univ_succ]
    linarith
  · unfold CoverGood; decide
  · unfold CoverGood; decide

def repP6A : Fin 6→Finset (Fin 6) := ![{3,4,5},{2,4,5},{0,1,5},{0,1,4},{1,2,3},{0,2,3}]
def repP6B : Fin 6→ℤ := ![1,1,1,1,1,1]
theorem certificate_P6 : RepCertificate repP6A repP6B (1/3) 2 (P6Rows) := by
  apply certify_rep
  · decide
  · norm_num
  · decide
  · intro r
    fin_cases r
    · change mass (fun _ : Fin 6=>(1/3:ℚ)) ({3,4,5}:Finset (Fin 6))=1
      have hc : ({3,4,5}:Finset (Fin 6)).card=3 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/3:ℚ)) ({2,4,5}:Finset (Fin 6))=1
      have hc : ({2,4,5}:Finset (Fin 6)).card=3 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/3:ℚ)) ({0,1,5}:Finset (Fin 6))=1
      have hc : ({0,1,5}:Finset (Fin 6)).card=3 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/3:ℚ)) ({0,1,4}:Finset (Fin 6))=1
      have hc : ({0,1,4}:Finset (Fin 6)).card=3 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/3:ℚ)) ({1,2,3}:Finset (Fin 6))=1
      have hc : ({1,2,3}:Finset (Fin 6)).card=3 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/3:ℚ)) ({0,2,3}:Finset (Fin 6))=1
      have hc : ({0,2,3}:Finset (Fin 6)).card=3 := by decide
      norm_num [mass,hc]
  · intro z hz
    have h0 := hz 0
    have h0' : z 3+z 4+z 5=0 := by
      change mass z ({3,4,5}:Finset (Fin 6))=0 at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : z 2+z 4+z 5=0 := by
      change mass z ({2,4,5}:Finset (Fin 6))=0 at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : z 0+z 1+z 5=0 := by
      change mass z ({0,1,5}:Finset (Fin 6))=0 at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : z 0+z 1+z 4=0 := by
      change mass z ({0,1,4}:Finset (Fin 6))=0 at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : z 1+z 2+z 3=0 := by
      change mass z ({1,2,3}:Finset (Fin 6))=0 at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : z 0+z 2+z 3=0 := by
      change mass z ({0,2,3}:Finset (Fin 6))=0 at h5
      simpa [mass,add_assoc] using h5
    funext j
    fin_cases j
    · change z 0=0; linarith
    · change z 1=0; linarith
    · change z 2=0; linarith
    · change z 3=0; linarith
    · change z 4=0; linarith
    · change z 5=0; linarith
  · norm_num [mass,Fin.sum_univ_succ]
  · intro z hz
    have h0 := hz 0
    have h0' : (1:ℚ)≤z 3+z 4+z 5 := by
      change (1:ℚ)≤mass z ({3,4,5}:Finset (Fin 6)) at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : (1:ℚ)≤z 2+z 4+z 5 := by
      change (1:ℚ)≤mass z ({2,4,5}:Finset (Fin 6)) at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : (1:ℚ)≤z 0+z 1+z 5 := by
      change (1:ℚ)≤mass z ({0,1,5}:Finset (Fin 6)) at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : (1:ℚ)≤z 0+z 1+z 4 := by
      change (1:ℚ)≤mass z ({0,1,4}:Finset (Fin 6)) at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : (1:ℚ)≤z 1+z 2+z 3 := by
      change (1:ℚ)≤mass z ({1,2,3}:Finset (Fin 6)) at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : (1:ℚ)≤z 0+z 2+z 3 := by
      change (1:ℚ)≤mass z ({0,2,3}:Finset (Fin 6)) at h5
      simpa [mass,add_assoc] using h5
    simp [mass,Fin.sum_univ_succ]
    linarith
  · unfold CoverGood; decide
  · unfold CoverGood; decide

def repP6dualA : Fin 6→Finset (Fin 6) := ![{0,1,2},{0,1,3},{2,3,4},{2,3,5},{0,4,5},{1,4,5}]
def repP6dualB : Fin 6→ℤ := ![2,2,2,2,2,2]
theorem certificate_P6dual : RepCertificate repP6dualA repP6dualB (2/3) 4 (P6DualRows) := by
  apply certify_rep
  · decide
  · norm_num
  · decide
  · intro r
    fin_cases r
    · change mass (fun _ : Fin 6=>(2/3:ℚ)) ({0,1,2}:Finset (Fin 6))=2
      have hc : ({0,1,2}:Finset (Fin 6)).card=3 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(2/3:ℚ)) ({0,1,3}:Finset (Fin 6))=2
      have hc : ({0,1,3}:Finset (Fin 6)).card=3 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(2/3:ℚ)) ({2,3,4}:Finset (Fin 6))=2
      have hc : ({2,3,4}:Finset (Fin 6)).card=3 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(2/3:ℚ)) ({2,3,5}:Finset (Fin 6))=2
      have hc : ({2,3,5}:Finset (Fin 6)).card=3 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(2/3:ℚ)) ({0,4,5}:Finset (Fin 6))=2
      have hc : ({0,4,5}:Finset (Fin 6)).card=3 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(2/3:ℚ)) ({1,4,5}:Finset (Fin 6))=2
      have hc : ({1,4,5}:Finset (Fin 6)).card=3 := by decide
      norm_num [mass,hc]
  · intro z hz
    have h0 := hz 0
    have h0' : z 0+z 1+z 2=0 := by
      change mass z ({0,1,2}:Finset (Fin 6))=0 at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : z 0+z 1+z 3=0 := by
      change mass z ({0,1,3}:Finset (Fin 6))=0 at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : z 2+z 3+z 4=0 := by
      change mass z ({2,3,4}:Finset (Fin 6))=0 at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : z 2+z 3+z 5=0 := by
      change mass z ({2,3,5}:Finset (Fin 6))=0 at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : z 0+z 4+z 5=0 := by
      change mass z ({0,4,5}:Finset (Fin 6))=0 at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : z 1+z 4+z 5=0 := by
      change mass z ({1,4,5}:Finset (Fin 6))=0 at h5
      simpa [mass,add_assoc] using h5
    funext j
    fin_cases j
    · change z 0=0; linarith
    · change z 1=0; linarith
    · change z 2=0; linarith
    · change z 3=0; linarith
    · change z 4=0; linarith
    · change z 5=0; linarith
  · norm_num [mass,Fin.sum_univ_succ]
  · intro z hz
    have h0 := hz 0
    have h0' : (2:ℚ)≤z 0+z 1+z 2 := by
      change (2:ℚ)≤mass z ({0,1,2}:Finset (Fin 6)) at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : (2:ℚ)≤z 0+z 1+z 3 := by
      change (2:ℚ)≤mass z ({0,1,3}:Finset (Fin 6)) at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : (2:ℚ)≤z 2+z 3+z 4 := by
      change (2:ℚ)≤mass z ({2,3,4}:Finset (Fin 6)) at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : (2:ℚ)≤z 2+z 3+z 5 := by
      change (2:ℚ)≤mass z ({2,3,5}:Finset (Fin 6)) at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : (2:ℚ)≤z 0+z 4+z 5 := by
      change (2:ℚ)≤mass z ({0,4,5}:Finset (Fin 6)) at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : (2:ℚ)≤z 1+z 4+z 5 := by
      change (2:ℚ)≤mass z ({1,4,5}:Finset (Fin 6)) at h5
      simpa [mass,add_assoc] using h5
    simp [mass,Fin.sum_univ_succ]
    linarith
  · unfold CoverGood; decide
  · unfold CoverGood; decide

def repC1A : Fin 6→Finset (Fin 6) := ![{0,1},{0,2},{0,3},{1,2,3,5},{1,2,3,4},{4,5}]
def repC1B : Fin 6→ℤ := ![1,1,1,2,2,1]
theorem certificate_C1 : RepCertificate repC1A repC1B (1/2) 3 (CRows 0) := by
  apply certify_rep
  · decide
  · norm_num
  · decide
  · intro r
    fin_cases r
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,1}:Finset (Fin 6))=1
      have hc : ({0,1}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,2}:Finset (Fin 6))=1
      have hc : ({0,2}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,3}:Finset (Fin 6))=1
      have hc : ({0,3}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({1,2,3,5}:Finset (Fin 6))=2
      have hc : ({1,2,3,5}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({1,2,3,4}:Finset (Fin 6))=2
      have hc : ({1,2,3,4}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({4,5}:Finset (Fin 6))=1
      have hc : ({4,5}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
  · intro z hz
    have h0 := hz 0
    have h0' : z 0+z 1=0 := by
      change mass z ({0,1}:Finset (Fin 6))=0 at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : z 0+z 2=0 := by
      change mass z ({0,2}:Finset (Fin 6))=0 at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : z 0+z 3=0 := by
      change mass z ({0,3}:Finset (Fin 6))=0 at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : z 1+z 2+z 3+z 5=0 := by
      change mass z ({1,2,3,5}:Finset (Fin 6))=0 at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : z 1+z 2+z 3+z 4=0 := by
      change mass z ({1,2,3,4}:Finset (Fin 6))=0 at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : z 4+z 5=0 := by
      change mass z ({4,5}:Finset (Fin 6))=0 at h5
      simpa [mass,add_assoc] using h5
    funext j
    fin_cases j
    · change z 0=0; linarith
    · change z 1=0; linarith
    · change z 2=0; linarith
    · change z 3=0; linarith
    · change z 4=0; linarith
    · change z 5=0; linarith
  · norm_num [mass,Fin.sum_univ_succ]
  · intro z hz
    have h0 := hz 0
    have h0' : (1:ℚ)≤z 0+z 1 := by
      change (1:ℚ)≤mass z ({0,1}:Finset (Fin 6)) at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : (1:ℚ)≤z 0+z 2 := by
      change (1:ℚ)≤mass z ({0,2}:Finset (Fin 6)) at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : (1:ℚ)≤z 0+z 3 := by
      change (1:ℚ)≤mass z ({0,3}:Finset (Fin 6)) at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : (2:ℚ)≤z 1+z 2+z 3+z 5 := by
      change (2:ℚ)≤mass z ({1,2,3,5}:Finset (Fin 6)) at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : (2:ℚ)≤z 1+z 2+z 3+z 4 := by
      change (2:ℚ)≤mass z ({1,2,3,4}:Finset (Fin 6)) at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : (1:ℚ)≤z 4+z 5 := by
      change (1:ℚ)≤mass z ({4,5}:Finset (Fin 6)) at h5
      simpa [mass,add_assoc] using h5
    simp [mass,Fin.sum_univ_succ]
    linarith
  · unfold CoverGood; decide
  · unfold CoverGood; decide

def repC2A : Fin 6→Finset (Fin 6) := ![{0,1},{0,2},{1,2},{3,4},{3,5},{4,5}]
def repC2B : Fin 6→ℤ := ![1,1,1,1,1,1]
theorem certificate_C2 : RepCertificate repC2A repC2B (1/2) 3 (CRows 1) := by
  apply certify_rep
  · decide
  · norm_num
  · decide
  · intro r
    fin_cases r
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,1}:Finset (Fin 6))=1
      have hc : ({0,1}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,2}:Finset (Fin 6))=1
      have hc : ({0,2}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({1,2}:Finset (Fin 6))=1
      have hc : ({1,2}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({3,4}:Finset (Fin 6))=1
      have hc : ({3,4}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({3,5}:Finset (Fin 6))=1
      have hc : ({3,5}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({4,5}:Finset (Fin 6))=1
      have hc : ({4,5}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
  · intro z hz
    have h0 := hz 0
    have h0' : z 0+z 1=0 := by
      change mass z ({0,1}:Finset (Fin 6))=0 at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : z 0+z 2=0 := by
      change mass z ({0,2}:Finset (Fin 6))=0 at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : z 1+z 2=0 := by
      change mass z ({1,2}:Finset (Fin 6))=0 at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : z 3+z 4=0 := by
      change mass z ({3,4}:Finset (Fin 6))=0 at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : z 3+z 5=0 := by
      change mass z ({3,5}:Finset (Fin 6))=0 at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : z 4+z 5=0 := by
      change mass z ({4,5}:Finset (Fin 6))=0 at h5
      simpa [mass,add_assoc] using h5
    funext j
    fin_cases j
    · change z 0=0; linarith
    · change z 1=0; linarith
    · change z 2=0; linarith
    · change z 3=0; linarith
    · change z 4=0; linarith
    · change z 5=0; linarith
  · norm_num [mass,Fin.sum_univ_succ]
  · intro z hz
    have h0 := hz 0
    have h0' : (1:ℚ)≤z 0+z 1 := by
      change (1:ℚ)≤mass z ({0,1}:Finset (Fin 6)) at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : (1:ℚ)≤z 0+z 2 := by
      change (1:ℚ)≤mass z ({0,2}:Finset (Fin 6)) at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : (1:ℚ)≤z 1+z 2 := by
      change (1:ℚ)≤mass z ({1,2}:Finset (Fin 6)) at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : (1:ℚ)≤z 3+z 4 := by
      change (1:ℚ)≤mass z ({3,4}:Finset (Fin 6)) at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : (1:ℚ)≤z 3+z 5 := by
      change (1:ℚ)≤mass z ({3,5}:Finset (Fin 6)) at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : (1:ℚ)≤z 4+z 5 := by
      change (1:ℚ)≤mass z ({4,5}:Finset (Fin 6)) at h5
      simpa [mass,add_assoc] using h5
    simp [mass,Fin.sum_univ_succ]
    linarith
  · unfold CoverGood; decide
  · unfold CoverGood; decide

def repC3A : Fin 6→Finset (Fin 6) := ![{0,1},{0,2},{3,4},{1,2,4,5},{1,2,3,5},{0,3,4,5}]
def repC3B : Fin 6→ℤ := ![1,1,1,2,2,2]
theorem certificate_C3 : RepCertificate repC3A repC3B (1/2) 3 (CRows 2) := by
  apply certify_rep
  · decide
  · norm_num
  · decide
  · intro r
    fin_cases r
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,1}:Finset (Fin 6))=1
      have hc : ({0,1}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,2}:Finset (Fin 6))=1
      have hc : ({0,2}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({3,4}:Finset (Fin 6))=1
      have hc : ({3,4}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({1,2,4,5}:Finset (Fin 6))=2
      have hc : ({1,2,4,5}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({1,2,3,5}:Finset (Fin 6))=2
      have hc : ({1,2,3,5}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,3,4,5}:Finset (Fin 6))=2
      have hc : ({0,3,4,5}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
  · intro z hz
    have h0 := hz 0
    have h0' : z 0+z 1=0 := by
      change mass z ({0,1}:Finset (Fin 6))=0 at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : z 0+z 2=0 := by
      change mass z ({0,2}:Finset (Fin 6))=0 at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : z 3+z 4=0 := by
      change mass z ({3,4}:Finset (Fin 6))=0 at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : z 1+z 2+z 4+z 5=0 := by
      change mass z ({1,2,4,5}:Finset (Fin 6))=0 at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : z 1+z 2+z 3+z 5=0 := by
      change mass z ({1,2,3,5}:Finset (Fin 6))=0 at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : z 0+z 3+z 4+z 5=0 := by
      change mass z ({0,3,4,5}:Finset (Fin 6))=0 at h5
      simpa [mass,add_assoc] using h5
    funext j
    fin_cases j
    · change z 0=0; linarith
    · change z 1=0; linarith
    · change z 2=0; linarith
    · change z 3=0; linarith
    · change z 4=0; linarith
    · change z 5=0; linarith
  · norm_num [mass,Fin.sum_univ_succ]
  · intro z hz
    have h0 := hz 0
    have h0' : (1:ℚ)≤z 0+z 1 := by
      change (1:ℚ)≤mass z ({0,1}:Finset (Fin 6)) at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : (1:ℚ)≤z 0+z 2 := by
      change (1:ℚ)≤mass z ({0,2}:Finset (Fin 6)) at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : (1:ℚ)≤z 3+z 4 := by
      change (1:ℚ)≤mass z ({3,4}:Finset (Fin 6)) at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : (2:ℚ)≤z 1+z 2+z 4+z 5 := by
      change (2:ℚ)≤mass z ({1,2,4,5}:Finset (Fin 6)) at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : (2:ℚ)≤z 1+z 2+z 3+z 5 := by
      change (2:ℚ)≤mass z ({1,2,3,5}:Finset (Fin 6)) at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : (2:ℚ)≤z 0+z 3+z 4+z 5 := by
      change (2:ℚ)≤mass z ({0,3,4,5}:Finset (Fin 6)) at h5
      simpa [mass,add_assoc] using h5
    simp [mass,Fin.sum_univ_succ]
    linarith
  · unfold CoverGood; decide
  · unfold CoverGood; decide

def repC4A : Fin 6→Finset (Fin 6) := ![{0,1},{0,2},{1,2,4,5},{1,2,3,5},{1,2,3,4},{0,3,4,5}]
def repC4B : Fin 6→ℤ := ![1,1,2,2,2,2]
theorem certificate_C4 : RepCertificate repC4A repC4B (1/2) 3 (CRows 3) := by
  apply certify_rep
  · decide
  · norm_num
  · decide
  · intro r
    fin_cases r
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,1}:Finset (Fin 6))=1
      have hc : ({0,1}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,2}:Finset (Fin 6))=1
      have hc : ({0,2}:Finset (Fin 6)).card=2 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({1,2,4,5}:Finset (Fin 6))=2
      have hc : ({1,2,4,5}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({1,2,3,5}:Finset (Fin 6))=2
      have hc : ({1,2,3,5}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({1,2,3,4}:Finset (Fin 6))=2
      have hc : ({1,2,3,4}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,3,4,5}:Finset (Fin 6))=2
      have hc : ({0,3,4,5}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
  · intro z hz
    have h0 := hz 0
    have h0' : z 0+z 1=0 := by
      change mass z ({0,1}:Finset (Fin 6))=0 at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : z 0+z 2=0 := by
      change mass z ({0,2}:Finset (Fin 6))=0 at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : z 1+z 2+z 4+z 5=0 := by
      change mass z ({1,2,4,5}:Finset (Fin 6))=0 at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : z 1+z 2+z 3+z 5=0 := by
      change mass z ({1,2,3,5}:Finset (Fin 6))=0 at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : z 1+z 2+z 3+z 4=0 := by
      change mass z ({1,2,3,4}:Finset (Fin 6))=0 at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : z 0+z 3+z 4+z 5=0 := by
      change mass z ({0,3,4,5}:Finset (Fin 6))=0 at h5
      simpa [mass,add_assoc] using h5
    funext j
    fin_cases j
    · change z 0=0; linarith
    · change z 1=0; linarith
    · change z 2=0; linarith
    · change z 3=0; linarith
    · change z 4=0; linarith
    · change z 5=0; linarith
  · norm_num [mass,Fin.sum_univ_succ]
  · intro z hz
    have h0 := hz 0
    have h0' : (1:ℚ)≤z 0+z 1 := by
      change (1:ℚ)≤mass z ({0,1}:Finset (Fin 6)) at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : (1:ℚ)≤z 0+z 2 := by
      change (1:ℚ)≤mass z ({0,2}:Finset (Fin 6)) at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : (2:ℚ)≤z 1+z 2+z 4+z 5 := by
      change (2:ℚ)≤mass z ({1,2,4,5}:Finset (Fin 6)) at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : (2:ℚ)≤z 1+z 2+z 3+z 5 := by
      change (2:ℚ)≤mass z ({1,2,3,5}:Finset (Fin 6)) at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : (2:ℚ)≤z 1+z 2+z 3+z 4 := by
      change (2:ℚ)≤mass z ({1,2,3,4}:Finset (Fin 6)) at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : (2:ℚ)≤z 0+z 3+z 4+z 5 := by
      change (2:ℚ)≤mass z ({0,3,4,5}:Finset (Fin 6)) at h5
      simpa [mass,add_assoc] using h5
    simp [mass,Fin.sum_univ_succ]
    linarith
  · unfold CoverGood; decide
  · unfold CoverGood; decide

def repC5A : Fin 6→Finset (Fin 6) := ![{2,3,4,5},{1,3,4,5},{0,3,4,5},{0,1,2,5},{0,1,2,4},{0,1,2,3}]
def repC5B : Fin 6→ℤ := ![2,2,2,2,2,2]
theorem certificate_C5 : RepCertificate repC5A repC5B (1/2) 3 (CRows 4) := by
  apply certify_rep
  · decide
  · norm_num
  · decide
  · intro r
    fin_cases r
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({2,3,4,5}:Finset (Fin 6))=2
      have hc : ({2,3,4,5}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({1,3,4,5}:Finset (Fin 6))=2
      have hc : ({1,3,4,5}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,3,4,5}:Finset (Fin 6))=2
      have hc : ({0,3,4,5}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,1,2,5}:Finset (Fin 6))=2
      have hc : ({0,1,2,5}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,1,2,4}:Finset (Fin 6))=2
      have hc : ({0,1,2,4}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
    · change mass (fun _ : Fin 6=>(1/2:ℚ)) ({0,1,2,3}:Finset (Fin 6))=2
      have hc : ({0,1,2,3}:Finset (Fin 6)).card=4 := by decide
      norm_num [mass,hc]
  · intro z hz
    have h0 := hz 0
    have h0' : z 2+z 3+z 4+z 5=0 := by
      change mass z ({2,3,4,5}:Finset (Fin 6))=0 at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : z 1+z 3+z 4+z 5=0 := by
      change mass z ({1,3,4,5}:Finset (Fin 6))=0 at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : z 0+z 3+z 4+z 5=0 := by
      change mass z ({0,3,4,5}:Finset (Fin 6))=0 at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : z 0+z 1+z 2+z 5=0 := by
      change mass z ({0,1,2,5}:Finset (Fin 6))=0 at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : z 0+z 1+z 2+z 4=0 := by
      change mass z ({0,1,2,4}:Finset (Fin 6))=0 at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : z 0+z 1+z 2+z 3=0 := by
      change mass z ({0,1,2,3}:Finset (Fin 6))=0 at h5
      simpa [mass,add_assoc] using h5
    funext j
    fin_cases j
    · change z 0=0; linarith
    · change z 1=0; linarith
    · change z 2=0; linarith
    · change z 3=0; linarith
    · change z 4=0; linarith
    · change z 5=0; linarith
  · norm_num [mass,Fin.sum_univ_succ]
  · intro z hz
    have h0 := hz 0
    have h0' : (2:ℚ)≤z 2+z 3+z 4+z 5 := by
      change (2:ℚ)≤mass z ({2,3,4,5}:Finset (Fin 6)) at h0
      simpa [mass,add_assoc] using h0
    have h1 := hz 1
    have h1' : (2:ℚ)≤z 1+z 3+z 4+z 5 := by
      change (2:ℚ)≤mass z ({1,3,4,5}:Finset (Fin 6)) at h1
      simpa [mass,add_assoc] using h1
    have h2 := hz 2
    have h2' : (2:ℚ)≤z 0+z 3+z 4+z 5 := by
      change (2:ℚ)≤mass z ({0,3,4,5}:Finset (Fin 6)) at h2
      simpa [mass,add_assoc] using h2
    have h3 := hz 3
    have h3' : (2:ℚ)≤z 0+z 1+z 2+z 5 := by
      change (2:ℚ)≤mass z ({0,1,2,5}:Finset (Fin 6)) at h3
      simpa [mass,add_assoc] using h3
    have h4 := hz 4
    have h4' : (2:ℚ)≤z 0+z 1+z 2+z 4 := by
      change (2:ℚ)≤mass z ({0,1,2,4}:Finset (Fin 6)) at h4
      simpa [mass,add_assoc] using h4
    have h5 := hz 5
    have h5' : (2:ℚ)≤z 0+z 1+z 2+z 3 := by
      change (2:ℚ)≤mass z ({0,1,2,3}:Finset (Fin 6)) at h5
      simpa [mass,add_assoc] using h5
    simp [mass,Fin.sum_univ_succ]
    linarith
  · unfold CoverGood; decide
  · unfold CoverGood; decide

end PubLean05
