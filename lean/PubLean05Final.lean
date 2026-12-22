import PubLean05Representatives

namespace PubLean05
open Finset
open scoped BigOperators
noncomputable section

lemma cast_fractional {n:ℕ} (q:Fin n→ℚ) :
    realFractional (fun i=>(q i:ℝ))=fractional q := by
  ext i
  simp only [realFractional,fractional,mem_filter,mem_univ,true_and]
  constructor
  · intro h; exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  · intro h; exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
lemma cast_active {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (q:Fin n→ℚ) :
    realActive A b (fun i=>(q i:ℝ))=active A b q := by
  ext r
  simp only [realActive,active,mem_filter,mem_univ,true_and,←cast_mass]
  constructor
  · intro h;exact_mod_cast h
  · intro h;exact_mod_cast h

/-- A rational vertex remains a vertex after embedding in the real
polytope. The rational active/bound matrix has a rational left inverse,
which is also a left inverse after casting to the reals. -/
theorem rational_vertex_cast {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (q:Fin n→ℚ)
    (vert:Vertex A b q) : RealVertex A b (fun i=>(q i:ℝ)) := by
  let x:Fin n→ℝ:=fun i=>q i
  let M:=vertexMatrix A b x
  let L:=Matrix.mulVecLin M
  have red := vertex_reduced A b q vert
  have hinj : Function.Injective L := by
    intro u v huv
    have hz : L (u-v)=0 := by rw [map_sub,huv,sub_self]
    have hd : Direction A b q (u-v) := by
      refine ⟨?_,?_⟩
      · intro i hi
        have hreal : i∉realFractional x := by rw [cast_fractional];exact hi
        have hh := congrFun hz (Sum.inr i)
        change M.mulVec (u-v) (Sum.inr i)=0 at hh
        rw [vertexMat_row_fixed A b x _ i hreal] at hh
        exact hh
      · intro r hr
        have hreal : r∈realActive A b x := by rw [cast_active];exact hr
        have hh := congrFun hz (Sum.inl r)
        change M.mulVec (u-v) (Sum.inl r)=0 at hh
        rw [vertexMat_row_active A b x _ r hreal] at hh
        exact hh
    exact sub_eq_zero.mp (red (u-v) hd)
  obtain ⟨g,hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let N:=g.toMatrix'
  have hNM : N*M=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,show N=g.toMatrix' from rfl,Matrix.toLin'_toMatrix']
    exact hg
  let cast:=Rat.castHom ℝ
  have hleft : N.map cast*M.map cast=1 := by rw [←Matrix.map_mul,hNM];simp
  refine ⟨cast_box q vert.1,cast_feasible A b q vert.2.1,?_⟩
  intro u v hu hv hfu hfv he
  let w:Fin n→ℝ:=u-v
  have hd : RealDirection A b x w := by
    refine ⟨?_,?_⟩
    · intro i hi
      have hh := real_not_frac_bound x (cast_box q vert.1) i hi
      change u i-v i=0
      have hmid : x i=(u i+v i)/2 := he i
      rcases hh with h|h <;> linarith [hmid,(hu i).1,(hv i).1,(hu i).2,(hv i).2]
    · intro r hr
      have ha := (mem_filter.mp hr).2
      have hsum : realMass x (A r)=(realMass u (A r)+realMass v (A r))/2 := by
        change (∑ i∈A r,x i)=_
        simp_rw [show ∀ i,x i=(u i+v i)/2 from he,div_eq_mul_inv,←sum_mul,sum_add_distrib]
        rfl
      have h1 := hfu r
      have h2 := hfv r
      change ∑ i∈A r,(u i-v i)=0
      rw [sum_sub_distrib]
      change realMass u (A r)-realMass v (A r)=0
      linarith
  have hz : (M.map cast).mulVec w=0 := by
    funext r
    rcases r with r|i
    · by_cases hr:r∈realActive A b x
      · simp only [M,Matrix.mulVec,dotProduct,Matrix.map_apply,vertexMatrix,if_pos hr,cast,Rat.coe_castHom,Pi.zero_apply]
        simp_rw [apply_ite,Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul]
        rw [←sum_filter]
        have heq : univ.filter (fun j=>j∈A r)=A r := by ext j;simp
        rw [heq]
        exact hd.2 r hr
      · simp [M,Matrix.mulVec,dotProduct,vertexMatrix,hr]
    · by_cases hi:i∈realFractional x
      · simp [M,Matrix.mulVec,dotProduct,vertexMatrix,hi]
      · simp only [M,Matrix.mulVec,dotProduct,Matrix.map_apply,vertexMatrix,if_neg hi,cast,Rat.coe_castHom,Pi.zero_apply]
        simp_rw [apply_ite,Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul]
        simp [eq_comm,hd.1 i hi]
  have hw : w=0 := by
    have hh := congrArg (Matrix.mulVec (N.map cast)) hz
    rw [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    exact hh
  exact sub_eq_zero.mp hw

lemma rational_optimal_cast {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (q:Fin n→ℚ)
    (ho:RatOptimal A b q) : RealOptimal A b (fun i=>(q i:ℝ)) := by
  refine ⟨cast_box q ho.1,cast_feasible A b q ho.2.1,?_⟩
  intro z hz hfz
  rw [←cast_mass]
  by_contra hn
  have hlt : realMass z univ<(mass q univ:ℝ) := lt_of_not_ge hn
  obtain ⟨p,hp,hfp,hcost⟩ := rational_approximation A b z hz hfz _ (sub_pos.mpr hlt)
  have hh : (mass q univ:ℝ)≤(mass p univ:ℝ) := by exact_mod_cast ho.2.2 p hp hfp
  linarith

/-- Each already verified representative is also an actual real optimum
vertex, not merely an optimum of the rational restriction. -/
theorem representative_real {n:ℕ} (A:Fin 6→Finset (Fin n)) (b:Fin 6→ℤ)
    (u:ℚ) (h:ℕ) (C:Finset (Finset (Fin n)×ℤ)) (cert:RepCertificate A b u h C) :
    RealVertex A b (fun _=> (u:ℝ)) ∧ RealOptimal A b (fun _=> (u:ℝ)) :=
  ⟨rational_vertex_cast A b (fun _=>u) cert.2.1,
    rational_optimal_cast A b (fun _=>u) cert.2.2.1⟩

theorem real_sharp_gap :
    RealOptimal sharpA sharpB (fun i=>(sharpX i:ℝ)) ∧
    ∃ T:Finset (Fin 4),CoverGood sharpA sharpB T ∧
      (∀ U,CoverGood sharpA sharpB U→T.card≤U.card) ∧
      (T.card:ℝ)-realMass (fun i=>(sharpX i:ℝ)) univ=1 := by
  obtain ⟨ho,T,hT,hmin,hgap⟩ := sharp_gap
  refine ⟨rational_optimal_cast sharpA sharpB sharpX ho,T,hT,hmin,?_⟩
  rw [←cast_mass]
  exact_mod_cast hgap

end
end PubLean05
