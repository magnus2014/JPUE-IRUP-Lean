import PubLean05RealVertex

namespace PubLean05
open Finset
open scoped BigOperators
noncomputable section

/-- Rational coefficients of all active equations, together with the
fixed coordinate equations. Inactive rows are padded with zero. -/
def vertexMatrix {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin n) ℚ :=
  fun r j=>match r with
    | Sum.inl k => if k∈realActive A b x then (if j∈A k then 1 else 0) else 0
    | Sum.inr i => if i∈realFractional x then 0 else (if i=j then 1 else 0)
def vertexRhs {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ) :
    (Fin m ⊕ Fin n)→ℚ :=
  fun r=>match r with
    | Sum.inl k=>if k∈realActive A b x then (b k:ℚ) else 0
    | Sum.inr i=>if x i=1 then 1 else 0

lemma real_not_frac_bound {n:ℕ} (x:Fin n→ℝ) (box:RealBox x) (i:Fin n) (h:i∉realFractional x) :
    x i=0 ∨ x i=1 := by
  by_cases h0:x i=0
  · exact Or.inl h0
  · right
    by_contra h1
    exact h (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (box i).1 (Ne.symm h0),lt_of_le_of_ne (box i).2 h1⟩)

lemma vertexMat_row_active {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ)
    (z:Fin n→ℚ) (r:Fin m) (hr:r∈realActive A b x) :
    (vertexMatrix A b x).mulVec z (Sum.inl r)=mass z (A r) := by
  change (∑ j,(if r∈realActive A b x then (if j∈A r then (1:ℚ) else 0) else 0)*z j)=_
  simp_rw [if_pos hr,ite_mul,one_mul,zero_mul]
  rw [←sum_filter]
  unfold mass
  congr 1
  ext j;simp
lemma vertexMat_row_fixed {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ)
    (z:Fin n→ℚ) (i:Fin n) (hi:i∉realFractional x) :
    (vertexMatrix A b x).mulVec z (Sum.inr i)=z i := by
  change (∑ j,(if i∈realFractional x then (0:ℚ) else (if i=j then 1 else 0))*z j)=_
  simp [hi,ite_mul,one_mul,zero_mul]

lemma vertexMat_injective {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ)
    (vert:RealVertex A b x) : Function.Injective (Matrix.mulVecLin (vertexMatrix A b x)) := by
  let L:=Matrix.mulVecLin (vertexMatrix A b x)
  intro u v huv
  have hz : L (u-v)=0 := by rw [map_sub,huv,sub_self]
  let w:Fin n→ℝ:=fun i=>((u-v) i:ℝ)
  have hd : RealDirection A b x w := by
    refine ⟨?_,?_⟩
    · intro i hi
      have hh := congrFun hz (Sum.inr i)
      change (vertexMatrix A b x).mulVec (u-v) (Sum.inr i)=0 at hh
      rw [vertexMat_row_fixed A b x _ i hi] at hh
      change ((u-v) i:ℝ)=0
      exact_mod_cast hh
    · intro r hr
      have hh := congrFun hz (Sum.inl r)
      change (vertexMatrix A b x).mulVec (u-v) (Sum.inl r)=0 at hh
      rw [vertexMat_row_active A b x _ r hr] at hh
      change realMass (fun i=>((u-v) i:ℝ)) (A r)=0
      rw [←cast_mass]
      exact_mod_cast hh
  have hw := realVertex_reduced A b x vert w hd
  apply sub_eq_zero.mp
  funext i
  have he := congrFun hw i
  change ((u-v) i:ℝ)=0 at he
  exact_mod_cast he

lemma vertex_equations_real {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ)
    (box:RealBox x) :
    ((vertexMatrix A b x).map (Rat.castHom ℝ)).mulVec x=
      (fun r=>(vertexRhs A b x r:ℝ)) := by
  funext r
  rcases r with r|i
  · by_cases hr:r∈realActive A b x
    · have h := (mem_filter.mp hr).2
      simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,vertexMatrix,vertexRhs,if_pos hr]
      simp_rw [Rat.coe_castHom,apply_ite,Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul]
      rw [←sum_filter]
      have he : univ.filter (fun j=>j∈A r)=A r := by ext j;simp
      rw [he]
      simpa [realMass] using h
    · simp [Matrix.mulVec,dotProduct,vertexMatrix,vertexRhs,hr]
  · by_cases hi:i∈realFractional x
    · have h := (mem_filter.mp hi).2.2
      simp [Matrix.mulVec,dotProduct,vertexMatrix,vertexRhs,hi,ne_of_lt h]
    · have hc := real_not_frac_bound x box i hi
      simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,vertexMatrix,vertexRhs,if_neg hi]
      simp_rw [Rat.coe_castHom,apply_ite,Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul]
      simp [eq_comm]
      rcases hc with h|h <;> simp [h]

/-- Every real vertex of a bounded binary covering polytope with integer
right sides is rational. The full-column-rank active system admits a
rational left inverse; casting that inverse to the reals recovers x. -/
theorem real_vertex_is_rational {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ)
    (vert:RealVertex A b x) :
    ∃ q:Fin n→ℚ,(fun i=>(q i:ℝ))=x ∧ Vertex A b q := by
  let M:=vertexMatrix A b x
  let L:=Matrix.mulVecLin M
  have hi := vertexMat_injective A b x vert
  obtain ⟨g,hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let N:=g.toMatrix'
  have hNM : N*M=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,show N=g.toMatrix' from rfl,Matrix.toLin'_toMatrix']
    change g.comp L=LinearMap.id
    exact hg
  let q := N.mulVec (vertexRhs A b x)
  let cast:=Rat.castHom ℝ
  have hleft : N.map cast*M.map cast=1 := by
    rw [←Matrix.map_mul, hNM]
    simp
  have hxeq := vertex_equations_real A b x vert.1
  have hcast : (fun i=>(q i:ℝ))=x := by
    have hh : (fun i=>(q i:ℝ))=(N.map cast).mulVec (fun i=>(vertexRhs A b x i:ℝ)) := by
      funext i
      exact RingHom.map_mulVec cast N (vertexRhs A b x) i
    rw [hh,←hxeq,Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec]

  have hbox : Box q := by
    intro i
    have he := congrFun hcast i
    change (q i:ℝ)=x i at he
    have h1 : (0:ℝ)≤(q i:ℝ) := by rw [he];exact (vert.1 i).1
    have h2 : (q i:ℝ)≤1 := by rw [he];exact (vert.1 i).2
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  have hfeas : CoverFeasible A b q := by
    intro r
    have hh := vert.2.1 r
    rw [←hcast,←cast_mass] at hh
    exact_mod_cast hh
  refine ⟨q,hcast,⟨hbox,hfeas,?_⟩⟩
  intro u v hu hv hfu hfv he
  have hh : (fun i=>(u i:ℝ))=(fun i=>(v i:ℝ)) := vert.2.2 _ _
    (cast_box u hu) (cast_box v hv) (cast_feasible A b u hfu) (cast_feasible A b v hfv)
    (fun i=>by rw [←hcast]; dsimp; exact_mod_cast he i)
  funext i
  exact_mod_cast congrFun hh i

/-- Full residual classification at any real vertex, via its exact
rational representative. Fixing integral coordinates is performed on
that representative; its cast is the original real vertex. -/
theorem real_vertex_classification {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℝ)
    (hm:m≤6) (vert:RealVertex A b x) :
    ∃ q:Fin n→ℚ,(fun i=>(q i:ℝ))=x ∧ Vertex A b q ∧
      ((¬∃ T:Finset (Fin ((fractional q).card)),T.card=⌈mass (resX q) univ⌉₊ ∧ CoverGood (resA A q) (resB A b q) T) →
      mass (resX q) univ=(⌈mass (resX q) univ⌉₊:ℚ) ∧
      ResidualClass (resA A q) (resB A b q) (resX q) ⌈mass (resX q) univ⌉₊) := by
  obtain ⟨q,hq,hv⟩ := real_vertex_is_rational A b x vert
  exact ⟨q,hq,hv,fun bad=>vertex_residual_classification A b q hm hv bad⟩
end
end PubLean05
